# SymJOSR on OSRIntegrationBase: SymJ as a kernel of the shared code. The driver, the reading
# of rules and the evaluation of their guards and results are the base's; the matcher,
# RUBI's predicates and utilities (FUNCS), and the steps that are not rules are SymJOSR's.
# `integrate(f, x; engine = :base)` uses it. The rules themselves are loaded and corrected
# (errata, host rules, rewritten rules) by the same code for both engines.

"""
    SymJOSR.OnBase

SymJ as a kernel of `OSRIntegrationBase`. `OnBase.SymJKernel(own)`: with `own` (the
default), a head's meaning is SymJOSR's, and the base's when SymJOSR has none; without it,
the other way around.
"""
module OnBase

using SymJ
using SymJ: Sym
import ..SymJOSR as J
import OSRIntegrationBase as OSR
import OSRIntegrationBase: number, intvar, symbol, constant, add, mul, pow, fncall,
    isnum, issym, issum, isprod, ispow, isfn, numval, terms, coef, factorpairs, base_exp,
    fnname, fnargs, symname, has, compile_pattern, prepare, foreachmatch

struct SymJKernel <: OSR.Kernel
    own::Bool
end
SymJKernel() = SymJKernel(true)

# ---- building and looking

number(::SymJKernel, v) = Sym(v)
intvar(::SymJKernel) = J.X
symbol(::SymJKernel, n::Symbol) = Sym(n)
constant(::SymJKernel, n::Symbol) = n === :Pi ? SymJ.PI : n === :E ? SymJ.E : Sym(im)
add(::SymJKernel, us) = sum(J._s, us; init = SymJ.ZERO)
mul(::SymJKernel, us) = prod(J._s, us; init = SymJ.ONE)
function pow(::SymJKernel, a, b)
    try
        J._s(a)^J._s(b)
    catch err
        err isa SymJ.DivisionByZero ? throw(DivideError()) : rethrow()
    end
end
fncall(::SymJKernel, n::Symbol, as) = SymJ.apply_function(n, Sym[J._s(a) for a in as])

for f in (:isnum, :issym, :issum, :isprod, :ispow, :isfn, :fnname, :fnargs)
    @eval $f(u::Sym) = J.$f(u)
end
_jl(v) = SymJ.isexact(v) && isreal(v) ? (r = Rational{BigInt}(v); isinteger(r) ? numerator(r) : r) : SymJ._jlnum(v)
numval(u::Sym) = _jl(J.numval(u))
terms(::SymJKernel, u::Sym) = J._terms(u)
coef(u::Sym) = _jl(J.coef(u))
factorpairs(u::Sym) = J.factorpairs(u)
base_exp(::SymJKernel, u::Sym) = J.base_exp(u)
symname(u::Sym) = isequal(u, SymJ.E) ? :ℯ : isequal(u, SymJ.PI) ? :π : u.name
has(u::Sym, x::Sym) = SymJ.has(u, x)
OSR.subst(::SymJKernel, u::Sym, x::Sym, v::Sym) = subs(u, x => v)

# ---- algebra: SymJ's own

OSR.splits_powers(::SymJKernel) = true
_try(f, u) = try f() catch err; (err isa InterruptException || J._timedout(err)) && rethrow(); u end
OSR.cancel(::SymJKernel, u::Sym) = _try(() -> SymJ.cancel(u), u)
OSR.gcd(::SymJKernel, u::Sym, v::Sym) = _try(() -> Base.gcd(u, v), SymJ.ONE)
OSR.factor(::SymJKernel, u::Sym) = _try(() -> SymJ.factor(u), u)
OSR.expand(::SymJKernel, u::Sym) = SymJ.expand(u)
OSR.derivative(::SymJKernel, u::Sym, x::Sym) = SymJ.diff(u, x)
OSR.surely_has(::SymJKernel, u, x) = u isa Sym && J._numerically_nonfree(u, x)

# ---- the meaning of heads and names

# integrals and local values: the base's, which know its driver
const _BASE_ONLY = ("IntSum", "IntTerm", "Unintegrable", "CannotIntegrate")
const _WRAPPED = Dict{String,Function}()       # filled below: f(K, args...) for each J.FUNCS[h]
function OSR.head_function(K::SymJKernel, h)
    f = get(OSR.FUNCS, h, nothing)
    f !== nothing && (!K.own || h in _BASE_ONLY) && return f
    get(_WRAPPED, h, f)
end
OSR.special_head(::SymJKernel, h) = h == "Apply" ? _apply : get(OSR.SPECIAL, h, nothing)
_apply(as, c) = J._apply_value(OSR.ev(as[1], c), OSR.ev(as[2], c))
OSR.atom(::SymJKernel, n) = get(J.ATOMS, n, nothing)
OSR.apply_head(::SymJKernel, f, vs) = J._s(f(vs...))
OSR.apply_head(K::SymJKernel, f::J.FuncName, vs) = OSR.head_function(K, f.name)(K, vs...)
OSR.apply_head(K::SymJKernel, f::OSR.FuncName, vs) = OSR.head_function(K, f.name)(K, vs...)
OSR.apply_head(K::SymJKernel, f::Symbol, vs) = fncall(K, f, vs)

# SymJOSR's utilities know a function's name as a J.FuncName, its own type
_value(v) = v isa OSR.FuncName ? J.FuncName(v.name) : v isa AbstractVector ? Any[_value(a) for a in v] : v
for (h, f) in J.FUNCS
    _WRAPPED[h] = (_, as...) -> f(map(_value, as)...)
end

# ---- patterns and matching

OSR.pattern_form(::SymJKernel, p) = p           # SymJ puts a pattern in its own form
function compile_pattern(::SymJKernel, p, free)
    try
        SymJ.pattern(J.pat(p))
    catch err
        err isa J.OSRError ? throw(OSR.OSRError(err.msg)) : rethrow()
    end
end
prepare(::SymJKernel, u::Sym) = u
function foreachmatch(f, ::SymJKernel, P, u::Sym)
    out = nothing
    SymJ.rule(P => d -> (r = f(d); r === nothing ? nothing : (out = r; SymJ.ONE)))(u)
    out
end

# a rule's slots that stand for one value, its factors that have to differ, and whether it
# has derivative slots: integration.jl
struct Info
    aliases::Vector{Pair{Symbol,Symbol}}
    distinct::Vector{Tuple{Any,Any}}
    derived::Bool
end
function OSR.rule_info(::SymJKernel, r)
    al = [Symbol(k) => Symbol(v) for (k, v) in J._slot_aliases(r.osr, r.guards)]
    derived = try J._has_partial(J.pat(r.osr)) catch err; err isa J.OSRError ? throw(OSR.OSRError(err.msg)) : rethrow() end
    Info(al, J._repeated_bases(r.osr), derived)
end
OSR.compiled_osr(::SymJKernel, info::Info, p) =
    isempty(info.aliases) ? p : J._rename_slots(p, Dict(string(k) => string(v) for (k, v) in info.aliases))
function OSR.bindings(K::SymJKernel, r, env)
    info = r.info::Info
    if info.derived
        env = J._derived_bindings(env)
        env === nothing && return nothing
    end
    if !isempty(info.aliases)
        env = Dict{Symbol,Any}(env)
        for (k, v) in info.aliases
            env[k] = env[v]
        end
    end
    if !isempty(info.distinct)
        c = OSR.Ctx(K, env, nothing, 0, false)
        for (a, b) in info.distinct
            (try isequal(OSR.ev(a, c), OSR.ev(b, c)) catch; false end) && return nothing
        end
    end
    env
end

# ---- which rules can match: ruleindex.jl

OSR.rule_index(::SymJKernel, rules) =
    J.RuleIndex([(rule = (lhs = r.pattern,), pattern = Any["Int", r.osr, "x_symbol"], constraints = r.guards) for r in rules])
mutable struct Subject
    u::Sym
    heads::UInt128
    nfactors::Int
    transcendental::Union{Nothing,Bool}
    trig::Union{Nothing,Bool}
end
OSR.subject(::SymJKernel, ix::J.RuleIndex, u) = Subject(u, J._head_mask(u, ix.bits), J._nfactors(u), nothing, nothing)
function OSR.may_match(::SymJKernel, ix::J.RuleIndex, i, s::Subject)
    J._may_match(ix, i, s.heads) && s.nfactors <= ix.maxfactors[i] || return false
    if ix.algebraic[i]
        s.transcendental === nothing && (s.transcendental = J._transcendental(s.u))
        s.transcendental && return false
    end
    if ix.inert[i]
        s.trig === nothing && (s.trig = J._function_of_trig_of_linear(s.u, J.X))
        s.trig || return false
    end
    true
end

# ---- steps that are not rules

OSR.normal_integrand(::SymJKernel, u) = J._s(u)
function OSR.after_rules(K::SymJKernel, st, u, depth)
    v = J._trig_canonical(u)
    J._state().int = (w, d) -> OSR.int(st, w, d)      # (integrates the parts below)
    if !isequal(v, u)
        w = OSR.int(st, v, depth + 1)
        w === nothing && haskey(st.partial, v) && get!(st.partial, u, st.partial[v])
        return w
    end
    for step in (J._frac_power_int, J._root_denominator_int, J._mixed_root_int)
        w = step(u, depth)
        w === nothing || return w
    end
end
OSR.keeps_partial(::SymJKernel) = true
OSR.tidy(::SymJKernel, v) = J._tidy_result(v)
OSR.time_limited(f, ::SymJKernel, seconds) = J._limited(f, seconds)
OSR.timed_out(::SymJKernel, err) = err isa OSR.TimedOut || J._timedout(err)

# ---- rules and integration

const _RULESETS = IdDict{Any,OSR.RuleSet}()
const _LOCK = ReentrantLock()
"the rules of `R`, a `SymJOSR.RuleSet`, for the base's driver (made once)"
rules(R::J.RuleSet, K = SymJKernel()) = @lock _LOCK get!(_RULESETS, (R, K)) do
    OSR.load_rules(K, ((r.file, Dict("id" => r.id, "pattern" => r.pattern, "constraints" => r.constraints, "result" => r.result)) for r in R.rules))
end
function integrate(f, x::Sym, R::OSR.RuleSet; timeout::Real = Inf, trace::Bool = false)
    st = J._new_call(nothing, nothing, timeout)
    Base.ScopedValues.with(J._CALL => st) do
        OSR.integrate(J._s(f), x, R; timeout = max(0.0, min(st.deadline, J._DEADLINE[]) - time()), trace)
    end
end

end
