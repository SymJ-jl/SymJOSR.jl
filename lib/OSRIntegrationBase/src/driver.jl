# The rules as loaded for a kernel, and integration with them.

struct Rule
    file::String
    id::Int
    pattern::Any            # as compiled by the kernel's matcher
    guards::Any
    result::Any
    osr::Any                # the pattern as read
    info::Any               # the kernel's: rule_info
end
Rule(file, id, pattern, guards, result, osr) = Rule(file, id, pattern, guards, result, osr, nothing)
Base.show(io::IO, r::Rule) = print(io, "Rule(", r.file, " #", r.id, ")")

# ---- what an integrand must have for a rule to match, seen without the matcher

function needed_functions!(out, p)
    isapp(p) || return out
    f = get(FUNCTION_NAMES, head(p), nothing)
    f === nothing || f in out || push!(out, f)
    foreach(a -> needed_functions!(out, a), args(p))
    out
end
function functions!(out, K, u)
    if isfn(u)
        push!(out, fnname(u))
        foreach(a -> functions!(out, K, a), fnargs(u))
    elseif issum(u)
        foreach(t -> functions!(out, K, t), terms(K, u))
    elseif isprod(u) || ispow(u)
        foreach(((b, e),) -> (functions!(out, K, b); functions!(out, K, e)), isprod(u) ? factorpairs(u) : (base_exp(K, u),))
    end
    out
end
# how many factors with x a pattern takes: each of its factors one, except that a slot not kept
# free of x may take any number, or none. (A single slot, u_, takes anything.)
function factor_range(p, free)
    fs = isapp(p) && head(p) == "Multiply" ? args(p) : (p,)
    lo = hi = 0
    for f in fs
        b = isapp(f) && head(f) == "Power" ? f[2] : f
        w = f isa AbstractString ? wildcard(f) : nothing
        if w !== nothing && w[1] !== :x
            w[1] in free || (hi = typemax(Int))
        elseif b isa AbstractString && (v = wildcard(b); v !== nothing && v[1] !== :x)
            # v_^m.: with m = 1, v_ in a product
            hi == typemax(Int) || (hi += 1)
        elseif _hasx(f, free)
            lo += 1
            hi == typemax(Int) || (hi += 1)
        elseif _hasslot(f, free)               # (a + b u_)^m: x may be in u
            hi == typemax(Int) || (hi += 1)
        end
    end
    lo:hi
end
_hasslot(p, free) = p isa AbstractString ? (w = wildcard(p); w !== nothing && !(w[1] in free)) :
    isapp(p) && any(a -> _hasslot(a, free), args(p))
_hasx(p, free) = p isa AbstractString ? (p == "x" || (w = wildcard(p); w !== nothing && w[1] === :x)) :
    isapp(p) && any(a -> _hasx(a, free), args(p))

# The default index: for each rule the functions the integrand must have, and how many factors
# with x it may have.
struct FormIndex
    needs::Vector{Vector{Symbol}}
    factors::Vector{UnitRange{Int}}
end
function rule_index(K::Kernel, rules)
    ps = [normal_pattern(r.osr) for r in rules]
    FormIndex([needed_functions!(Symbol[], p) for p in ps], [factor_range(p, free_names(r.guards)) for (p, r) in zip(ps, rules)])
end
subject(K::Kernel, ::FormIndex, u) = (functions!(Set{Symbol}(), K, u), count(f -> has(f, intvar(K)), factors(K, u)))
may_match(K::Kernel, ix::FormIndex, i, (fns, n)) = all(in(fns), ix.needs[i]) && n <= last(ix.factors[i]) &&
    (splits_powers(K) || n >= first(ix.factors[i]))

struct RuleSet{T<:Kernel,I}
    K::T
    rules::Vector{Rule}
    skipped::Vector{Pair{String,String}}      # rule => why
    index::I
end
RuleSet(K, rules, skipped) = RuleSet(K, rules, skipped, rule_index(K, rules))
Base.show(io::IO, R::RuleSet) = print(io, "RuleSet(", length(R.rules), " rules, ", length(R.skipped), " skipped)")

"""
    load_rules(K, files; keep) -> RuleSet
    load_rules(K, rules) -> RuleSet

The rules of OSR rule files (paths), in order, for which `keep(file, id)`; or of an iterable
of (file, rule) pairs, each rule as read from such a file. A rule with a head or pattern that
has no meaning here is skipped.
"""
load_rules(K::Kernel, files::AbstractVector{<:AbstractString}; keep = (file, id) -> true) =
    load_rules(K, ((basename(f), r) for f in files for r in JSON.parsefile(f)["rules"] if keep(basename(f), r["id"])))
function load_rules(K::Kernel, rules)
    out, skipped = Rule[], Pair{String,String}[]
    for (file, r) in rules
        x = load_rule(K, file, r)
        x isa Rule ? push!(out, x) : push!(skipped, string(file, " #", r["id"]) => "unsupported: " * join(x, ", "))
    end
    RuleSet(K, out, skipped)
end
"a rule as read, for the kernel; or what in it has no meaning here, a vector of names"
function load_rule(K::Kernel, file, r)
    p, gs, res = r["pattern"], r["constraints"], r["result"]
    isapp(p) && head(p) == "Int" && length(p) == 3 || return ["pattern is not Int[u, x]"]
    slots = slot_names!(Set{String}(), p)
    unk = unknown!(unknown!(Set{String}(), K, gs, slots), K, res, slots)
    isempty(unk) || return sort!(collect(unk))
    try
        info = rule_info(K, Rule(file, r["id"], nothing, gs, res, p[2]))
        P = compile_pattern(K, pattern_form(K, compiled_osr(K, info, p[2])), free_names(gs))
        Rule(file, r["id"], P, gs, res, p[2], info)
    catch err
        err isa OSRError || rethrow()
        [err.msg]
    end
end
"the pattern to compile, when rule_info changes it"
compiled_osr(::Kernel, info, p) = p

"the rule files of dir (paths), in the order of its order.txt: RUBI's, on which a rule's priority depends"
rule_files(dir::AbstractString) = [joinpath(dir, l) for l in eachline(joinpath(dir, "order.txt")) if !isempty(l)]

struct TimedOut <: Exception end
struct NotIntegrated <: Exception end          # an Int in a rule's result has no antiderivative

mutable struct State{R<:RuleSet}
    rules::R
    trace::Vector{Rule}
    deadline::Float64
    stack::Vector{Any}                         # the integrands being integrated
    done::Dict{Any,Any}                        # integrand => its antiderivative, or nothing
    prints::Vector{Any}                        # their fingerprints
    low::Int                                   # the lowest place on the stack a cycle went to
    block_left::Float64                        # seconds left for trial integrals (Block)
    partial::Dict{Any,Any}                     # integrand => its partial result: partial.jl
    cand::Any                                  # the current one's first partial result, or nothing
    cycled::Bool                               # the last failure of int was a cycle
end
State(R::RuleSet, deadline) = State(R, Rule[], deadline, Any[], Dict{Any,Any}(), Any[], typemax(Int), BLOCK_TIME[], Dict{Any,Any}(), nothing, false)
_check_deadline(st) = time() > st.deadline && throw(TimedOut())
const MAXDEPTH = 200

# What an integrand and its constant multiples of the same form have in common: the degrees and
# exponents of its factors, and the ratios of its values at three points. With three like it on
# the stack that are no larger, it is a cycle: 1.4.1 #2 and 1.1.1.7 #11 take (a + b x) (A + B x)
# to k (a + b x) (A + B x) and so on, k growing each round. (One or two are progress: 1.1.2.5 #18
# makes c + d x^2 and then e + f x^2 into c (1 + d/c x^2) and e (1 + f/e x^2).)
function fingerprint(K, u, x)
    try
        env = Dict{Symbol,Any}(_point(leaves!(Set{Symbol}(), K, u), 1))
        v(w) = value(K, w, env, Float64)
        shape = map(isprod(u) ? factorpairs(u) : [base_exp(K, u)]) do (b, e)
            cs = isequal(b, x) ? 1 : polycoeffs(K, b, x)
            (cs isa Int ? cs : cs === nothing ? -1 : length(cs) - 1, real(v(e)))
        end
        vs = map((0.37 + 0.21im, 0.83 - 0.34im, -0.59 + 0.72im)) do z
            env[symname(x)] = z
            v(u)
        end
        all(w -> isfinite(w) && !iszero(w), vs) || return nothing
        (sort!(vec(collect(shape))), vs[2] / vs[1], vs[3] / vs[1], leafcount(K, u))
    catch err
        err isa InterruptException && rethrow()
        nothing
    end
end
_alike(p, q) = p !== nothing && q !== nothing && p[4] >= q[4] && length(p[1]) == length(q[1]) &&
    all(((a, b),) -> a[1] == b[1] && isapprox(a[2], b[2]; rtol = 1e-9), zip(p[1], q[1])) &&
    isapprox(p[2], q[2]; rtol = 1e-9) && isapprox(p[3], q[3]; rtol = 1e-9)

# an antiderivative of u in the rules' variable, or nothing
function int(st::State, u, depth)
    K = st.rules.K
    x = intvar(K)
    _check_deadline(st)
    st.cycled = false
    depth > MAXDEPTH && return nothing
    has(u, x) || return mul(K, [u, x])
    if isprod(u)                               # Int[c u] = c Int[u], as RUBI's rules expect
        c = free_factors(K, u, x)
        if !isonenum(c)
            w = int(st, nonfree_factors(K, u, x), depth)
            return w === nothing ? nothing : mul(K, [c, w])
        end
    end
    u = normal_integrand(K, u)
    c = _proportional(K, u, x)
    if c !== nothing
        w = int(st, mul(K, [u, inv_(K, c)]), depth)
        return w === nothing ? nothing : mul(K, [c, w])
    end
    haskey(st.done, u) && return st.done[u]
    fp = fingerprint(K, u, x)
    i = findfirst(v -> isequal(v, u), st.stack)
    if i === nothing
        same = findall(p -> _alike(fp, p), st.prints)
        length(same) < 3 || (i = same[1])
    end
    i === nothing || (st.low = min(st.low, i); st.cycled = true; return nothing)        # a cycle
    push!(st.stack, u)
    push!(st.prints, fp)
    pos, low = length(st.stack), st.low
    st.low = typemax(Int)
    cand, st.cand = st.cand, nothing
    w = nothing
    try
        w = before_rules(K, st, u, depth)
        w === nothing && (w = _try_rules(st, u, depth))
        w === nothing && st.cand !== nothing && (st.partial[u] = st.cand)
        w === nothing && (w = after_rules(K, st, u, depth))
    finally
        pop!(st.stack)
        pop!(st.prints)
        st.cand = cand
    end
    # a failure is remembered unless a cycle to an integrand outside u cut it short
    (w !== nothing || st.low >= pos) && (st.done[u] = w)
    st.low = st.low < pos ? min(low, st.low) : low
    st.cycled = false
    w
end

function _try_rules(st, u, depth)
    K, ix = st.rules.K, st.rules.index
    s, sub = prepare(K, u), subject(K, ix, u)
    for (i, r) in enumerate(st.rules.rules)
        may_match(K, ix, i, sub) || continue
        _check_deadline(st)
        w = foreachmatch(b -> _apply(st, r, b, depth), K, r.pattern, s)
        w === nothing || return w
    end
end

# The constant (v/w)^m of u's factors v^m and w^n, v a multiple of w, or nothing:
#   v = a + b x and w = c + d x with b c - a d = 0, m and n not integers. 1.4.1 #74 and #75 are
#     for these, but they load after the 1.1.1 files, whose rules take b c - a d for nonzero;
#   v = c x and w = x, for a package that writes (c x)^(5/2) as c^2 x^2 sqrt(c x): it shows the
#     rules no power of c x, and undoes 1.4.1 #90, which would collect them.
function _proportional(K, u, x)
    isprod(u) || return nothing
    broken(e) = !isintnum(e) && !has(e, x)
    fs = factorpairs(u)
    if splits_powers(K) && any(((b, e),) -> isequal(b, x), fs)
        for (b, e) in fs
            isprod(b) && broken(e) && isequal(nonfree_factors(K, b, x), x) && return mul(K, [pow(K, b, e), pow(K, x, neg(K, e))])
        end
    end
    ls = Tuple{Any,Any,Any,Any}[]
    for (b, e) in fs
        issum(b) && broken(e) && has(b, x) || continue
        cs = polycoeffs(K, b, x)
        cs !== nothing && length(cs) == 2 && push!(ls, (b, e, cs[1], cs[2]))
    end
    for i in 2:length(ls), j in 1:i-1
        (v, m, a, b), (w, _, c, d) = ls[i], ls[j]
        isazero(K, sub(K, mul(K, [b, c]), mul(K, [a, d]))) && return mul(K, [pow(K, v, m), pow(K, w, neg(K, m))])
    end
end

# the rule's result for one match, or nothing: the next match is tried
function _apply(st, r::Rule, env, depth)
    _check_deadline(st)
    K = st.rules.K
    env = bindings(K, r, env)
    env === nothing && return nothing
    c = Ctx(K, env, st, depth, false)
    guards_hold(r.guards, c) || return nothing
    n = length(st.trace)
    push!(st.trace, r)
    v = try
        ev(r.result, c)
    catch err
        # whatever went wrong, no integral of a part or a division by zero, the rule is of no use
        (err isa InterruptException || timed_out(K, err)) && rethrow()
        nothing
    end
    v isa Number || (v !== nothing && _isexpr(K, v)) || (resize!(st.trace, n); return nothing)
    v = expr(K, v)
    if keeps_partial(K) && has_int(K, v)
        w = fill_partials(st, v)
        if w === nothing
            st.cand === nothing && (st.cand = v)
            resize!(st.trace, n)
        end
        return w
    end
    v
end

"""
    integrate(f, x, R::RuleSet; timeout = Inf, trace = false)

An antiderivative of `f` in `x` by the rules `R`, or `nothing`. With `trace`, a named tuple
of it, the rules applied, in the order they were, and `status`: `:integrated`, `:unevaluated` or
`:timeout`.
"""
function integrate(f, x, R::RuleSet; timeout::Real = Inf, trace::Bool = false)
    K = R.K
    st = State(R, deadline(K, timeout))
    status = :integrated
    v = try
        with_state(K, st) do
            time_limited(() -> int(st, subst(K, expr(K, f), x, intvar(K)), 0), K, max(0.0, st.deadline - time()))
        end
    catch err
        timed_out(K, err) || rethrow()
        status = :timeout
        nothing
    end
    v === nothing ? (status === :timeout || (status = :unevaluated)) : (v = subst(K, tidy(K, v), intvar(K), x))
    trace ? (result = v, steps = st.trace, status = status) : v
end
