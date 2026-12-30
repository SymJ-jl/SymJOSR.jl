# The RUBI rule set for SymJ, and integration with it. The driver is OSRIntegrationBase's;
# kernel.jl is what it needs of SymJ.

"A RUBI rule as loaded: its file (relative to `rules/`) and id, `osr` (the pattern as read), `guards`, `result`."
const OSRRule = OSR.Rule

struct RuleSet
    rules::Vector{OSRRule}
    skipped::Vector{NamedTuple{(:file, :id, :reason),Tuple{String,Int,String}}}
    missing::Dict{String,Int}     # unsupported head or name => number of rules it stops
    source::Any
    errata::Vector{NamedTuple{(:file, :id, :action, :issue),Tuple{String,Int,String,String}}}  # OSR errata applied
    base::OSR.RuleSet{Kernel.SymJKernel,RuleIndex}      # the rules with their index (ruleindex.jl), for the driver
end
RuleSet(rules, skipped, missing, source, errata) =
    RuleSet(rules, skipped, missing, source, errata, OSR.RuleSet(Kernel.SymJKernel(), rules, Pair{String,String}[]))
Base.show(io::IO, R::RuleSet) =
    print(io, "RuleSet(", length(R.rules), " rules loaded, ", length(R.skipped), " skipped)")

const _RULESETS = Dict{Any,RuleSet}()

const KERNEL = Kernel.SymJKernel()

# ---- reading a rule: what a pattern needs besides SymJ's matcher (Kernel.Info)

# In Mathematica a product never has one base twice (Sin[x] Sin[x] is Sin[x]^2), so a
# pattern u. Sin[a. + b. x]^m. Sin[c. + d. x]^n. (4.7.9 #92) needs two different sines.
# SymJ's matcher splits sin(x)^2 into sin(x)^1 sin(x)^1; the rule then applies where
# RUBI's does not. The pairs of factors of a product pattern with the same function head,
# as expressions in the rule's names, whose values must differ.
_unslot(n) = n isa AbstractString ? (w = wildcard(n); w === nothing ? n : string(w[1])) :
             n isa AbstractVector ? Any[_unslot(a) for a in n] : n
function _repeated_bases(p)
    (isapp(p) && head(p) == "Multiply") || return Tuple{Any,Any}[]
    base(n) = isapp(n) && head(n) == "Power" ? base(n[2]) : n
    fs = [base(a) for a in args(p)]
    fn(n) = isapp(n) && !(head(n) in ("Add", "Multiply", "Power", "Rational", "Complex")) && wildcard(head(n)) === nothing
    out = Tuple{Any,Any}[]
    for i in eachindex(fs), j in i+1:length(fs)
        fn(fs[i]) && fn(fs[j]) && head(fs[i]) == head(fs[j]) && push!(out, (_unslot(fs[i]), _unslot(fs[j])))
    end
    out
end

# EqQ[v, y] between two slots that the pattern binds plainly (v_, y_: not optional, not
# typed, not heads): the pattern uses one slot for both, so the matcher only offers
# candidates where they are the same, and v is bound to y's value for the constraints and
# the result. 9.3 #16, u (a. + b. y)^m. (c. + d. v)^n. (e. + f. w)^p. (g. + h. z)^q. with
# EqQ[v, y] && EqQ[w, y] && EqQ[z, y], matched any four factors (a k-factor integrand
# gives ~k^4 candidates, all but a few rejected by the EqQ tests: 5 s for one attempt on
# (B - A x)(b - a x)^3/(sqrt(-x) x^2 (x^2 + 1))). Values that are equal but not identical
# in SymJ's form no longer match; EqQ itself still runs.
# The slots renamed, as name => the name it takes (the earliest of its group).
function _slot_aliases(p, cons)
    plain = Dict{String,Bool}()                 # name => every occurrence is name_
    heads = _head_slots!(Set{String}(), p)
    walk(n) = if n isa AbstractString
        w = wildcard(n)
        w === nothing || (k = string(w[1]); plain[k] = get(plain, k, true) && w[2] === :blank && w[3] === nothing)
    elseif n isa AbstractVector
        foreach(walk, n)
    end
    walk(p)
    ok(k) = get(plain, k, false) && k != "x" && !(k in heads)
    rep = Dict{String,String}()
    find(k) = (r = get(rep, k, k); r == k ? k : find(r))
    for g in cons
        (g isa AbstractVector && length(g) == 3 && g[1] == "EqQ" && g[2] isa String && g[3] isa String) || continue
        a, b = find(g[2]), find(g[3])
        (a != b && ok(a) && ok(b)) || continue
        a, b = minmax(a, b)                     # a deterministic representative
        rep[b] = a
    end
    Dict(k => find(k) for k in keys(rep))
end
_rename_slots(n::AbstractString, al) = (w = wildcard(n); w !== nothing && haskey(al, string(w[1])) ? al[string(w[1])] * "_" : n)
_rename_slots(n::AbstractVector, al) = Any[_rename_slots(a, al) for a in n]
_rename_slots(n, al) = n
# the head slots of a pattern (F in F_[u])
function _head_slots!(out, n)
    if n isa AbstractVector && isapp(n)
        w = head(n) isa AbstractString ? wildcard(head(n)) : nothing
        w === nothing || push!(out, string(w[1]))
        foreach(a -> _head_slots!(out, a), n)
    end
    out
end

# whether a pattern names a ∂ slot (derivatives.jl), by a walk over it: printing the
# pattern to look overflowed the stack of a WebAssembly build on deep patterns
_has_partial(e::Symbol) = occursin('∂', String(e))
_has_partial(e::AbstractString) = occursin('∂', e)
_has_partial(e::Expr) = any(_has_partial, e.args)
_has_partial(e::QuoteNode) = _has_partial(e.value)
_has_partial(e::Union{Number,Function}) = false
_has_partial(e) = occursin('∂', string(e))

# RUBI's load order. The rule files are tried in this order, and a rule's priority is its
# place in it: Rubi.m's order is not section order (1.4.1, which integrates sums term by
# term, comes after 1.1-1.3), and some files in the OSR tree are not loaded by RUBI 4.16.1.
const RUBI_LOAD_ORDER = filter!(l -> !isempty(l) && !startswith(l, '#'),
    readlines(joinpath(@__DIR__, "rubi_load_order.txt")))

# a path relative to root with / as separator on every system: rule files are named
# this way (HOST_MISSING, the `files` filters), and relpath gives \ on Windows
_relpath(p, root) = replace(relpath(p, root), '\\' => '/')

"""
    rule_files(dir = rules_dir()) -> Vector{String}

The rule files, relative to `rules/`, in RUBI's load order. A file of RUBI's that the
OSR tree does not have is left out with a warning.
"""
function rule_files(dir = rules_dir())
    root = joinpath(dir, "rules")
    bybase = Dict{String,String}()
    for (d, _, fs) in walkdir(root), f in fs
        endswith(f, ".json") && f != "meta.json" && (bybase[f[1:end-5]] = _relpath(joinpath(d, f), root))
    end
    out = String[]
    for n in RUBI_LOAD_ORDER
        f = get(bybase, replace(n, ' ' => '-'), nothing)
        f === nothing ? @warn("SymJOSR: RUBI rule file $n is not in the OSR tree") : push!(out, f)
    end
    out
end

# the rule r of the file f, or the heads and names in it that have no meaning here
_mkrule(f, r) = OSR.load_rule(KERNEL, f, r)

"""
    load_rules(; files = nothing, reload = false) -> RuleSet

The RUBI rules of the OpenSymbolicRules Integration data (see [`rules_dir`](@ref)), in
RUBI's load order, as SymJ rules. `files`, if given, keeps the rule files whose path
(relative to `rules/`) contains one of the strings, e.g. `files = ["1.1.1-linear"]`.
Rules that use a predicate, utility or function not yet supported are skipped; the
`skipped` and `missing` fields of the result say which and why.
"""
function load_rules(; files = nothing, reload::Bool = false)
    dir = rules_dir()
    key = (dir, files === nothing ? nothing : Tuple(files))
    reload || haskey(_RULESETS, key) && return _RULESETS[key]
    order = rule_files(dir)
    files === nothing || filter!(f -> any(s -> occursin(s, f), files), order)
    rules, skipped, missing = OSRRule[], NamedTuple{(:file, :id, :reason),Tuple{String,Int,String}}[], Dict{String,Int}()
    recs, applied = errata(dir), NamedTuple{(:file, :id, :action, :issue),Tuple{String,Int,String,String}}[]
    for f in order
        data = JSON.parsefile(joinpath(dir, "rules", f))
        rs, a = _apply_errata(data["rules"], f, get(data, "identity", nothing), recs)
        append!(applied, a)
        if haskey(HOST_MISSING, f)
            have = JSON.json(rs)
            extra = [r for r in HOST_MISSING[f] if !occursin("\"" * r["head"] * "\"", have)]
            rs = vcat([r for r in extra if get(r, "at", "start") != "end"], rs,
                      [r for r in extra if get(r, "at", "start") == "end"])
        end
        for r in rs
            g = get(HOST_GUARDS, (f, r["id"]), nothing)
            g === nothing || (r = merge(Dict{String,Any}(r), Dict{String,Any}("constraints" => vcat(g, r["constraints"]))))
            x = try
                _mkrule(f, _whole_exponent_rule(_over_roots_rule(_active_trig_rule(r))))
            catch err
                err isa InterruptException && rethrow()
                msg = err isa OSRError ? err.msg : sprint(showerror, err)
                (msg = first(split(msg, '\n')); missing[msg] = get(missing, msg, 0) + 1)
                push!(skipped, (file = f, id = r["id"], reason = msg))
                continue
            end
            if x isa OSRRule
                push!(rules, x)
                r2 = _split_power_rule(r)
                r2 === nothing || push!(rules, _mkrule(f, r2))
            else
                for h in x
                    missing[h] = get(missing, h, 0) + 1
                end
                push!(skipped, (file = f, id = r["id"], reason = "unsupported: " * join(x, ", ")))
            end
        end
    end
    _RULESETS[key] = RuleSet(rules, skipped, missing, rules_version(), applied)
end

"""
    unsupported_heads(R::RuleSet = load_rules())

The heads and names that keep rules from loading, most frequent first, with the number
of rules each one stops (a rule can be stopped by several).
"""
unsupported_heads(R::RuleSet = load_rules()) = sort!(collect(R.missing); by = last, rev = true)

# ---- the state of an integration

# The driver's state and the polynomials' coefficients found so far (_coeffs), for the
# functions that a rule calls. It is a ScopedValue, set for each call of integrate, so that
# integrations on different tasks or threads each have their own; nothing outside of one.
struct CallState
    state::OSR.State
    coeffs::Dict{Tuple{Sym,Sym},Union{Nothing,Vector{Sym}}}
end
CallState(st::OSR.State) = CallState(st, Dict{Tuple{Sym,Sym},Union{Nothing,Vector{Sym}}}())
const _CALL = Base.ScopedValues.ScopedValue{Union{Nothing,CallState}}(nothing)
_state() = _CALL[]

# Deprecated: a deadline for every integration in the session, before integrate had its
# timeout keyword (SymJIntegrate set it). Still honored; not task-safe.
const _DEADLINE = Ref(Inf)
# When an integration started now stops: inside another one (a nested integrate) the outer
# deadline still applies, and so does a SymJ time limit around the call
# (SymJ.with_time_limit), so that it also stops the search over the rules.
function _deadline(timeout::Real)
    t, st = time(), _state()
    min(t + Float64(timeout), st === nothing ? Inf : st.state.deadline, t + SymJ.time_remaining_before_limit(), _DEADLINE[])
end
_check_deadline() = (st = _state(); st === nothing || OSR._check_deadline(st.state); nothing)
# The same limit for SymJ's own long computations (cancel, gcd, expand, …), which
# _check_deadline can't reach: run under SymJ.with_time_limit, they throw
# SymJ.TimeLimitExceeded past it, taken as TimedOut. (A call nested in another keeps the
# outer, earlier limit: with_time_limit never extends one.)
_limited(f, timeout::Real) = isfinite(timeout) ? SymJ.with_time_limit(f, timeout) : f()
_timedout(err) = err isa TimedOut || err isa SymJ.TimeLimitExceeded

# ---- the cycle key (Kernel's cycle_key)

# The driver's cycle test also compares integrands up to constant factors, by a key: the integrand
# without its factors free of x, and with each sum (also under an integer power) divided
# by the content of its terms. An integrand whose key is on the stack is a cycle unless it
# is its own key: taking a constant out of a sum, 1/(c sin(x) - c) -> 1/(sin(x) - 1)/c,
# is progress (4.2.2.3 #1). 1.2.3.3 #54 went (e x^n + d)^2/D -> (expansion, 9.3 #59; the perfect square,
# 9.3 #44) -> (2 e^2 x^n + 2 d e)^2/D -> ..., each round 4 e^2 times the last and the
# coefficients squared, until e^2048 had SymJ factoring 600-digit integers.
function _cycle_key(u::Sym)
    if isprod(u)
        return prod((_cycle_key_factor(a, e) for (a, e) in factorpairs(u) if has(a, X) || has(e, X)); init = SymJ.ONE)
    end
    ispow(u) && return _cycle_key_factor(powbase(u), powexp(u))
    issum(u) ? _primitive_sum(u) : u
end
_cycle_key_factor(a::Sym, e) = (issum(a) && _isinteger(e)) ? _primitive_sum(a)^e : a^e
# a sum divided by the gcd of its terms' factors free of x (or itself, when that gcd
# can't be taken)
# c can be an argument of gcd: built from symbols and rational numbers by sums, products
# and nonnegative integer powers. gcd throws for others ("gcd requires polynomials with
# numeric coefficients": 680 times in 200 s of searching, ~2 ms each at the search's
# stack depth); they are skipped first.
function _gcd_ok(c::Sym)
    issym(c) && return true
    isnum(c) && return _isrational(c)
    ispow(c) && return _isinteger(powexp(c)) && _rat(powexp(c)) >= 0 && _gcd_ok(powbase(c))
    if isprod(c)
        all(e -> _isinteger(e) && _rat(e) >= 0, exps(c)) || return false
        return all(_gcd_ok, bases(c)) && _isrational(Sym(coef(c)))
    end
    issum(c) && return all(_gcd_ok, subexprs(c)) && all(x -> _isrational(Sym(x)), termcoefs(c)) && _isrational(Sym(constterm(c)))
    false
end
# A coefficient that is not a polynomial, (a b B - a^2 C)/a, is cancelled first: 1.1.1.7
# #16 went (a + b x) Q -> (a + b x)^2 (b B - a C + b C x) (1.4.1 #2) -> (a + b x) 7 d f h Q
# (1.1.1.7 #11) -> ..., the content d f h growing each round, and with the /a no key
# took it out.
function _primitive_sum(u::Sym)
    ts = _terms(u)
    cs = Sym[FUNCS["FreeFactors"](t, X) for t in ts]
    changed = false
    for (i, c) in enumerate(cs)
        _gcd_ok(c) && continue
        c = try
            cancel(c)
        catch err
            err isa InterruptException && rethrow()
            return u
        end
        _gcd_ok(c) || return u
        cs[i] = c
        changed = true
    end
    g = try
        reduce(gcd, cs)
    catch err
        err isa InterruptException && rethrow()
        return u
    end
    (iszero(g) || has(g, X)) && return u
    isone(g) && !changed && return u
    sum((FUNCS["NonfreeFactors"](t, X) * cancel(c / g) for (t, c) in zip(ts, cs)); init = SymJ.ZERO)
end

# ---- steps that are not rules, taken when no rule integrates u (Kernel's after_rules)

# an antiderivative of v by the driver at work, or nothing
_int_or_nothing(v::Sym, depth::Int) = OSR.int(_state().state, v, depth + 1)

# SymJ writes (c x)^r with |r| > 1 not integer as c^k x^k (c x)^(r - k) ((e x)^(5/2) is
# e^2 x^2 sqrt(e x)), where Mathematica keeps the power, and RUBI's rules match it whole:
# 7.1.2's Int[(d x)^m (a + b asinh(c x))^n] by parts (7.1.5 #237) matches nothing. When
# no rule integrates u, each such factor (c x)^s (c free of x, s not an integer) is taken
# out as RUBI's 9.1 #14 does, (c x)^s/x^s Int[u x^s/(c x)^s] ((c x)^s/x^s is constant), so
# that the rules see x^r (with d = 1). Otherwise a power (c x^q)^(j/k) inside u, as in a
# sum (1.1.3.2 #2974: b/(c x^3)^(3/2) is b/(c x^3 sqrt(c x^3)), which 1.1.3.2 #110's
# (a + b (c x^q)^n)^p does not match), is c^(j/k) x^(q j/k) T^j with T = (c x^q)^(1/k)/
# (c^(1/k) x^(q/k)) constant, the substitution #110 makes: u is integrated with T a new
# symbol, which is then put back. The answer, or nothing.
function _frac_power_int(u::Sym, depth::Int)
    isprod(u) || return _frac_power_inside(u, depth)
    K = one(Sym)
    v = u
    for (f, s) in factorpairs(u)
        (isprod(f) && _isrational(s) && !isinteger(_rat(s))) || continue
        c = FUNCS["FreeFactors"](f, X)
        (isequal(_s(f / c), X)) || continue        # f = c x
        K *= f^s / X^s
        v = v * X^s / f^s
    end
    isone(K) && return _frac_power_inside(u, depth)
    w = _int_or_nothing(_s(v), depth)
    w === nothing ? nothing : _s(K * w)
end
# Not a rule of RUBI's: for b = A + β sqrt(Q), Q quadratic, with A^2 - β^2 Q = -β^2 d (x -
# x0)^2, ∫ dx/b = (1/β) ∫ dx/sqrt(Q) - (x - x0)/b, with no pole at x0, where 1/b has none
# (rationalized, 1/(1 + sqrt(1 - x^2)) gives sqrt(1 - x^2)/x - 1/x). And ∫ f/b by parts with
# it for an f whose derivative is algebraic, such as asin(x) (Charlwood #14): RUBI's
# by-parts rules want a ∫ dx/b without inverse functions. The antiderivative, or nothing.
function _root_denominator_int(u::Sym, depth::Int)
    d = _root_denominator(u)
    d === nothing && return nothing
    f, b, A, β, Q = d
    df = has(f, X) ? _s(diff(f, X)) : SymJ.ZERO
    iszero(df) || (_transcendental_in_x(f) && !_transcendental_in_x(df)) || return nothing
    x0 = _double_root(A, β, Q)
    x0 === nothing && return nothing
    w = _int_or_nothing(_s(1 / sqrt(Q)), depth)
    w === nothing && return nothing
    w = _s(w / β - (X - x0) / b)
    iszero(df) && return _s(f * w)
    z = _int_or_nothing(_s(df * w), depth)
    z === nothing ? nothing : _s(expand(f * w) - z)
end
# (f, c, q, k): f = c x^q (c free of x and not 1, q free of x) the base of a power of u
# with exponent j/k not an integer, the first found
function _frac_power_base(e::Sym)
    ps = isprod(e) ? factorpairs(e) : ispow(e) ? (base_exp(e),) : ()
    for (f, s) in ps
        (isprod(f) && _isrational(s) && !isinteger(_rat(s))) || continue
        c = FUNCS["FreeFactors"](f, X)
        r = _s(f / c)
        q = isequal(r, X) ? SymJ.ONE : (ispow(r) && isequal(powbase(r), X) && !has(powexp(r), X)) ? powexp(r) : nothing
        (q === nothing || isone(c)) && continue
        return (f, c, q, denominator(_rat(s)))
    end
    for a in subexprs(e)
        a isa Sym || continue
        t = _frac_power_base(a)
        t === nothing || return t
    end
    nothing
end
function _frac_power_inside(u::Sym, depth::Int)
    t = _frac_power_base(u)
    t === nothing && return nothing
    f, c, q, k = t
    g = f^(1 // k)                                 # (c x^q)^(1/k)
    T = OSR.fresh(KERNEL, "T")
    v = _s(subs(u, g => c^(1 // k) * X^(q / k) * T))
    t2 = _frac_power_base(v)
    (isequal(v, u) || !has(v, T) || (t2 !== nothing && isequal(t2[1], f))) && return nothing
    w = _int_or_nothing(v, depth)
    w === nothing ? nothing : _s(subs(w, T => g / (c^(1 // k) * X^(q / k))))
end

# ---- integration

"""
    integrate(f, x; rules = load_rules(), trace = false, timeout = Inf)

An antiderivative of `f` in `x` by the RUBI rules, or `nothing` when they do not give
one, or not within `timeout` seconds. With `trace = true`, a named tuple of the result,
the rules applied, in order, and why it stopped: `status` is `:integrated`,
`:unevaluated` (no antiderivative from the rules) or `:timeout`.

The time limit is checked before each rule is tried and for each candidate match, and
SymJ's own long computations (`cancel`, `gcd`, `expand`, …) stop at it too
(`SymJ.with_time_limit`), so a call stops soon after it; the final tidying of the answer
is not limited. A `SymJ.with_time_limit` around the call limits it the same way. Calls on
different tasks or threads are independent. A call made during another (nested) also
keeps the outer call's deadline.
"""
integrate(f, x::Sym; rules::RuleSet = load_rules(), trace::Bool = false, timeout::Real = Inf) =
    OSR.integrate(_s(f), x, rules.base; trace, timeout)

_has_int(e::Sym) = isfn(e, :Int) || anychild(_has_int, e)

# an answer as it is shown: trig functions of v + π/2 and of imaginary arguments back as
# those of v and hyperbolic ones, and i's multiplied out
function _tidy_result(v)
    w = _activate_hyperbolic(_unshift(v))
    # (log(e^x) as x can make a denominator 0: RUBI's ∫ 1/(x log(e^x)) has
    # 1/(x - log(e^x)), 3.5 #153; then the answer keeps log(e^x))
    w = try
        _log_exp(w)
    catch err
        err isa SymJ.DivisionByZero || rethrow()
        w
    end
    _has_imaginary(w) ? expand(w) : w
end

# log(e^w) as w, w linear in x: the same up to a constant (2πik), so in an antiderivative
# (RUBI's answers have x where the substitution v = e^x leaves log(e^x))
function _log_exp(u)
    u isa Sym || return u
    isatom(u) && return u
    if isfn1(u, :log)
        a = fnarg(u)
        ispow(a) && isequal(powbase(a), SymJ.E) && FUNCS["LinearQ"](powexp(a), X) && return powexp(a)
    end
    mapparts(_log_exp, u)
end
