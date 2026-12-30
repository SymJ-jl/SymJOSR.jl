# The RUBI rule set as SymJ rules, and integration with it.

struct OSRRule
    file::String          # the rule file, relative to rules/
    id::Int
    rule::SymJ.Rule       # the SymJ rule: pattern, then guards and result in its right side
    pattern::Any          # the OSR pattern, constraints and result, as read
    constraints::Any
    result::Any
end
Base.show(io::IO, r::OSRRule) = print(io, "OSRRule(", r.file, " #", r.id, ")")

struct RuleSet
    rules::Vector{OSRRule}
    skipped::Vector{NamedTuple{(:file, :id, :reason),Tuple{String,Int,String}}}
    missing::Dict{String,Int}     # unsupported head or name => number of rules it stops
    source::Any
    errata::Vector{NamedTuple{(:file, :id, :action, :issue),Tuple{String,Int,String,String}}}  # OSR errata applied
    index::RuleIndex              # the rules by the functions their patterns need (ruleindex.jl)
end
RuleSet(rules, skipped, missing, source, errata) = RuleSet(rules, skipped, missing, source, errata, RuleIndex(rules))
Base.show(io::IO, R::RuleSet) =
    print(io, "RuleSet(", length(R.rules), " rules loaded, ", length(R.skipped), " skipped)")

const _RULESETS = Dict{Any,RuleSet}()

# ---- the depth of Int[...] recursion, and the trace of rules applied

# 2.1's by-parts rule, Int[(c + d x)^m F^(…)] with Int[(c + d x)^(m-1) F^(…)] in its result,
# nests one Int per degree: x^91 e^-x needs 91. (At 400, x^300 e^-x overflowed Julia's stack.)
const MAXDEPTH = Ref(200)
const DEBUG = Ref(false)      # print each rule as it fires

# ---- reading a rule

function _slotnames!(out, n)
    if n isa AbstractString
        w = wildcard(n)
        w === nothing || push!(out, string(w[1]))
    elseif n isa AbstractVector
        foreach(a -> _slotnames!(out, a), n)
    end
    out
end

# the heads and names in constraints and result that have no meaning here
function _unknown!(out, n, slots)
    if n isa AbstractString
        n == "x" || n in slots || haskey(ATOMS, n) || haskey(FUNCS, n) || push!(out, n)
    elseif isapp(n) && head(n) == "MatchQ" && length(n) == 3
        # MatchQ[u, pattern] or MatchQ[u, Condition[pattern, test]]: the pattern's names
        # are bound in the test; a pattern that can't be translated is unsupported
        _unknown!(out, n[2], slots)
        p, test = _matchq_parts(n[3])
        outer = _outer_names!(String[], p)
        foreach(nm -> _unknown!(out, nm, slots), outer)          # bound by the rule
        try
            SymJ.pattern(pat(_with_values(p, Dict{String,Any}(nm => Sym(Symbol(nm)) for nm in outer))))
        catch err
            err isa InterruptException && rethrow()
            push!(out, "MatchQ pattern: " * first(sprint(showerror, err), 60))
            return out
        end
        test === nothing || _unknown!(out, test, union(slots, _slotnames!(Set{String}(), p)))
    elseif isapp(n) && head(n) in ("With", "Module") && length(n) == 3
        # With[{v = e, …}, body]: the values see the rule's names, the body also the locals
        bs = try
            _local_bindings(n[2], head(n) == "Module")
        catch err
            err isa OSRError || rethrow()
            push!(out, err.msg)
            return out
        end
        foreach(((_, e),) -> e === nothing || _unknown!(out, e, slots), bs)
        _unknown!(out, n[3], union(slots, first.(bs)))
    elseif isapp(n) && head(n) == "Sum" && length(n) == 3 && isapp(n[3]) && length(n[3]) == 4 && n[3][2] isa AbstractString
        # Sum[u, {k, lo, hi}]: k is bound in u
        foreach(a -> _unknown!(out, a, slots), n[3][3:4])
        _unknown!(out, n[2], union(slots, [n[3][2]]))
    elseif isapp(n)
        h = head(n)
        haskey(FUNCS, h) || haskey(SPECIAL, h) || h in slots || push!(out, h)
        foreach(a -> _unknown!(out, a, slots), args(n))
    elseif n isa AbstractVector
        foreach(a -> _unknown!(out, a, slots), n)
    end
    out
end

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

function _mkrule(file, r)
    p = r["pattern"]
    (isapp(p) && head(p) == "Int" && length(p) == 3) || throw(OSRError("pattern is not Int[u, x]"))
    slots = _slotnames!(Set{String}(), p)
    unk = _unknown!(Set{String}(), r["constraints"], slots)
    _unknown!(unk, r["result"], slots)
    isempty(unk) || return unk
    cons, res = r["constraints"], r["result"]
    aliases = [Symbol(k) => Symbol(v) for (k, v) in _slot_aliases(p[2], cons)]
    pe = pat(isempty(aliases) ? p[2] : _rename_slots(p[2], Dict(string(k) => string(v) for (k, v) in aliases)))
    holder = Ref{OSRRule}()
    derived = _has_partial(pe)                  # Derivative[n_][f_][x_] slots
    dups = _repeated_bases(p[2])
    rhs = function (d)
        _check_deadline()                          # once per candidate match
        if derived
            d = _derived_bindings(d)
            d === nothing && return nothing
        end
        if !isempty(aliases)                       # v bound to y's value (_slot_aliases)
            d = Dict{Symbol,Any}(d)
            for (k, v) in aliases
                d[k] = d[v]
            end
        end
        c = Ctx(d, _state().depth)
        guards_hold(cons, c) || return nothing
        for (b1, b2) in dups
            (try isequal(_s(ev(b1, c)), _s(ev(b2, c))) catch; false end) && return nothing
        end
        DEBUG[] && (k = _state().depth; println("  "^k, "[", k, "] ", holder[].file, " #", holder[].id))
        v = try
            ev(res, c)
        catch err
            # Unintegrable in a sub-integral: this rule does not lead to an antiderivative,
            # and the next is tried (RUBI commits to a rule once it applies; here one
            # branch's failure, a cycle among rules for instance, would stop the whole
            # integration while another rule could do it)
            err isa GiveUp && !err.limit && return nothing
            (err isa GiveUp || _timedout(err)) && rethrow()
            err isa InterruptException && rethrow()
            return nothing
        end
        v isa Sym || v isa Number || return nothing
        if v isa Sym && _has_int(v)                # a sub-integral left: likewise, unless
            st = _state()                          # the partial results cancel it
            st === _NO_CALL && return nothing      # (a rule called outside integrate)
            w = _fill_partials(v, st)
            if w === nothing
                st.cand === nothing && (st.cand = v)
                return nothing
            end
            v = w
        end
        # no answer computed past the deadline: a SymJ computation it stopped may have
        # been taken (in a predicate's catch) as a weaker or different answer
        _check_deadline()
        t = _state().trace
        t === nothing || push!(t, holder[])
        v
    end
    sr = SymJ.rule(pe => rhs)
    holder[] = OSRRule(file, r["id"], sr, p, cons, res)
end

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
                push!(skipped, (file = f, id = r["id"], reason = "unsupported: " * join(sort!(collect(x)), ", ")))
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

# ---- integration

# The state of one integration: its rules, the trace of the rules applied (or nothing),
# its deadline (time() at which it stops), the depth of the current Int[...] and the
# integrands being integrated (see Cycle). It is a ScopedValue, set for each call by
# integrate (and the test runner's _check), so that integrations on different tasks or
# threads each have their own. Outside of one, _NO_CALL's (no rules, no deadline) is used.
mutable struct CallState
    rules::Union{Nothing,RuleSet}
    trace::Union{Nothing,Vector{OSRRule}}
    deadline::Float64
    depth::Int
    stack::Vector{Sym}
    keys::Vector{Sym}
    failed::Set{Sym}
    done::Dict{Sym,Sym}
    cycle_low::Int
    coeffs::Dict{Tuple{Sym,Sym},Union{Nothing,Vector{Sym}}}   # _coeffs, remembered
    block_left::Float64             # seconds left for trial integrals (Block, 4.7.5 #72)
    partial::Dict{Sym,Sym}          # failed integrands' partial results (see _fill_partials)
    cand::Union{Nothing,Sym}        # the current _int's first partial result
    int::Any                        # integrates (v, depth) for _int_or_nothing when another
                                    # driver than _int is at work (onbase.jl), or nothing
end
CallState(rules, trace, deadline) = CallState(rules, trace, deadline, 0, Sym[], Sym[], Set{Sym}(), Dict{Sym,Sym}(), typemax(Int),
    Dict{Tuple{Sym,Sym},Union{Nothing,Vector{Sym}}}(), BLOCK_TIME[], Dict{Sym,Sym}(), nothing, nothing)
const _NO_CALL = CallState(nothing, nothing, Inf)
const _CALL = Base.ScopedValues.ScopedValue{CallState}(_NO_CALL)
_state() = _CALL[]
# a new integration's state, with deadline time() + timeout; inside another integration
# (a nested integrate), the outer deadline still applies, and so does a SymJ time limit
# around the call (SymJ.with_time_limit), so that it also stops the search over the rules
function _new_call(rules, trace, timeout::Real)
    t = time()
    CallState(rules, trace, min(t + Float64(timeout), _state().deadline, t + SymJ.time_remaining_before_limit()))
end

# an unevaluated integral
_inert_int(u) = apply_function(:Int, Sym[u, X])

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
function _int_or_nothing(v::Sym, depth::Int)
    other = _state().int
    other === nothing || return other(v, depth + 1)
    w = try
        _int(v, depth + 1)
    catch err
        (err isa GiveUp && !err.limit) || err isa Cycle || rethrow()
        return nothing
    end
    _has_int(w) ? nothing : w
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
    T = _fresh("T")
    v = _s(subs(u, g => c^(1 // k) * X^(q / k) * T))
    t2 = _frac_power_base(v)
    (isequal(v, u) || !has(v, T) || (t2 !== nothing && isequal(t2[1], f))) && return nothing
    w = _int_or_nothing(v, depth)
    w === nothing ? nothing : _s(subs(w, T => g / (c^(1 // k) * X^(q / k))))
end

# The integrals in a sum whose terms have no elementary antiderivative can cancel: RUBI
# integrates such terms by parts, for instance, keeps what it can't integrate as an inert
# integral, and Mathematica's Plus cancels the two with opposite signs (6.2.1 #71:
# x/cosh(x)^(3/2) + x sqrt(cosh(x))). Here an integrand no rule integrates is still Int(u),
# with the first rule result that left an integral in it (RUBI's choice) kept as its
# partial result. A rule result with integrals left in it has them replaced by their
# partial results, up to 8 rounds; it is taken only if no integral is left, or if those
# left have zero coefficients (_zero_ints).
function _int_nodes!(out, e::Sym)
    if isfn(e, :Int)
        push!(out, e)
    else
        eachchild(a -> _int_nodes!(out, a), e)
    end
    out
end
function _fill_partials(v::Sym, st)
    isempty(st.partial) && return nothing
    for _ in 1:8
        ps = Pair{Sym,Sym}[]
        for n in _int_nodes!(Sym[], v)
            p = get(st.partial, fnargs(n)[1], nothing)
            p === nothing || push!(ps, n => p)
        end
        isempty(ps) && return _zero_ints(v)
        v = _s(subs(v, ps...))
        _has_int(v) || return v
    end
    nothing
end

# v without its integrals when each one's coefficient is zero: canonical forms need not
# show it (6.6.1 #13 leaves (1/3) sqrt(i csc(ix)) - (i/3) csc(ix)/sqrt(i csc(ix)) times
# Int(x/sqrt(sin(ix))); SymJ keeps i csc and sqrt(i csc) apart). v is linear in them.
function _zero_ints(v::Sym)
    ns = unique(_int_nodes!(Sym[], v))
    ts = [_fresh("I") for _ in ns]
    w = _s(subs(v, (n => t for (n, t) in zip(ns, ts))...))
    _has_int(w) && return nothing                  # an integral inside another function
    for t in ts
        c = _s(diff(w, t))
        SymJ.has(c, t) && return nothing           # not linear in it
        _eq(c, 0) || return nothing
    end
    _s(subs(w, (t => 0 for t in ts)...))
end

struct TimedOut <: Exception end
# Deprecated: a deadline for every integration in the session, before integrate had its
# timeout keyword (SymJIntegrate set it). Still honored; not task-safe.
const _DEADLINE = Ref(Inf)
# The time limit is checked on entry to _int, before each rule is tried and for each
# candidate match of a rule (its right side): a large integrand can keep one _int busy
# trying ~7,000 rules for minutes without entering another (1.3.1 #157 took 860 s).
function _check_deadline()
    t = time()
    (t > _state().deadline || t > _DEADLINE[]) && throw(TimedOut())
    nothing
end
# The same limit for SymJ's own long computations (cancel, gcd, expand, …), which
# _check_deadline can't reach: run under SymJ.with_time_limit, they throw
# SymJ.TimeLimitExceeded past it, taken as TimedOut. (A call nested in another keeps the
# outer, earlier limit: with_time_limit never extends one.)
_limited(f, timeout::Real) = isfinite(timeout) ? SymJ.with_time_limit(f, timeout) : f()
_timedout(err) = err isa TimedOut || err isa SymJ.TimeLimitExceeded

# The integrands being integrated, outermost first. A step that comes back to one of
# them made no progress (RUBI's rules never do that, but approximations such as our
# ExpandIntegrand can hand an integrand back unchanged), so it fails with Cycle, and the
# rule whose result needed it is rejected: the next rule is tried.
struct Cycle <: Exception end
# a cycle back to the i-th integrand on the stack
function _cycle(st, i)
    st.cycle_low = min(st.cycle_low, i)
    throw(Cycle())
end

# Int[x^m (c x)^n ..., x] for a product of powers of x and of c x, at least one of each:
# x u/(s + 1), s the sum of the exponents, or x u log(x) when s = -1 (x u is then
# piecewise constant); nothing for any other integrand
function _monomial_int(u::Sym)
    isprod(u) || return nothing
    s, cx = SymJ.ZERO, false
    for (a, e) in factorpairs(u)
        SymJ.has(e, X) && return nothing
        if !isequal(a, X)
            isprod(a) && isequal(FUNCS["NonfreeFactors"](a, X), X) || return nothing
            cx = true
        end
        s += e
    end
    cx && any(a -> isequal(a, X), bases(u)) || return nothing
    _eq(s, -1) ? u * X * log(X) : u * X / (s + 1)
end

# The cycle test also compares integrands up to constant factors, by a key: the integrand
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

# u has non-integer powers of two linear factors that are constant multiples of each other,
# (a + b x)^m (c + d x)^n with b c - a d = 0, such as sqrt(1 - c x) sqrt(c x - 1). RUBI's
# rules for that, 1.4.1 #74/#75 (Int[u (a+b v)^m (c+d v)^n] := (a+b v)^m/(c+d v)^m Int[u (c+d
# v)^(m+n)]), load after the 1.1.1.x rules, which assume b c - a d != 0: 1.1.1.3 #71 then
# substitutes the ratio of the two, a constant, and gives an answer with derivative 0
# (7.2.5 #71, by parts with sqrt(c x - 1)/(sqrt(1 - c x) (1 + c x)) left). Such an
# integrand is given to 1.4.1 #74/#75 first.
const _DEPENDENT_LINEAR = ("1-algebraic/1.4-miscellaneous/1.4.1-Algebraic-function-simplification.json", (74, 75))
function _dependent_linear(u::Sym)
    isprod(u) || return false
    ls = Tuple{Sym,Sym}[]                          # (a, b) of each a + b x with a non-integer power
    for (f, e) in factorpairs(u)
        b, k = ispow(f) ? base_exp(f) : (f, e)
        ispow(f) && !isone(e) && continue
        (_isinteger(k) || has(k, X) || !has(b, X) || !FUNCS["LinearQ"](b, X)) && continue
        push!(ls, (FUNCS["Coefficient"](b, X, Sym(0)), FUNCS["Coefficient"](b, X, Sym(1))))
    end
    any(iszero(expand(b1 * a2 - a1 * b2)) for (i, (a1, b1)) in enumerate(ls) for (a2, b2) in ls[i+1:end])
end
const _DEPENDENT_LINEAR_RULES = IdDict{RuleSet,Vector{OSRRule}}()
_dependent_linear_rules(R::RuleSet) = get!(_DEPENDENT_LINEAR_RULES, R) do
    f, ids = _DEPENDENT_LINEAR
    OSRRule[r for r in R.rules if r.file == f && r.id in ids]
end

function _int(u::Sym, depth::Int)
    depth > MAXDEPTH[] && throw(GiveUp(u, true))
    _check_deadline()
    # constant factors outside: Int[a*u] = a*Int[u]. RUBI's results keep them outside
    # (Star[a, Int[u, x]]), so its rules never see one; SymJ's canonical form puts them
    # back in, where rules such as 1.1.3.7 #1 (Pq = a) rewrite the integrand to itself.
    if isprod(u)
        c = FUNCS["FreeFactors"](u, X)
        isone(c) || return c * _int(FUNCS["NonfreeFactors"](u, X), depth)
    end
    # a constant integrand: Int[a, x] = a*x. RUBI's rule for it is in the older "9.1
    # Integrand simplification rules", which its load order leaves out.
    SymJ.has(u, X) || return u * X
    # x^m (c x)^n: SymJ writes (c x)^(m + n) so, with c^m taken out (RUBI keeps it whole:
    # its 1.4.1 rule Int[v^m (b v)^n] := 1/b^m Int[(b v)^(m + n)] then comes back here)
    w = _monomial_int(u)
    w === nothing || return w
    st = _state()
    # an integrand already tried in this integration: the same answer, or the same failure
    u in st.failed && return _inert_int(u)
    w = get(st.done, u, nothing)
    w === nothing || return w
    i = findfirst(v -> isequal(v, u), st.stack)
    i === nothing || _cycle(st, i)
    key = _cycle_key(u)
    if !isequal(key, u)
        i = findfirst(v -> isequal(v, key), st.keys)
        i === nothing || _cycle(st, i)
    end
    R = st.rules::RuleSet
    old = st.depth
    st.depth = depth
    # Mathematica's automatic forms of products of trig functions (1/csc(x) is sin(x),
    # csc(x) sin(x)^2 is sin(x), cos(x) tan(x) is sin(x)), which RUBI's rules expect, are
    # tried only when the rules give up on u itself (9.3 #1, Unintegrable[u, x]): SymJ's
    # sin/cos forms are what many rules match (1/sin(x) as csc(x) everywhere lost 66 problems)
    v = _trig_canonical(u)
    push!(st.stack, u)
    push!(st.keys, key)
    pos = length(st.stack)
    low = st.cycle_low
    st.cycle_low = typemax(Int)
    local sub
    ix = R.index
    hm = _head_mask(u, ix.bits)
    deact = nothing                                # FunctionOfTrigOfLinearQ[u, x], when needed
    tf = nothing                                   # _transcendental(u), when needed
    nf = nothing                                   # _nfactors(u)
    cand0 = st.cand
    st.cand = nothing
    local cand
    try
        if _dependent_linear(u)                    # 1.4.1 #74/#75 first: see _DEPENDENT_LINEAR
            for r in _dependent_linear_rules(R)
                w = r.rule(u)
                if w !== nothing
                    w = _s(w)
                    st.trace === nothing && (st.done[u] = w)
                    return w
                end
            end
        end
        for (i, r) in enumerate(R.rules)
            if !_may_match(ix, i, hm)              # its pattern needs a function u lacks
                INDEX_CHECK[] && _pattern_matches(r, u) && Threads.atomic_add!(INDEX_MISSES, 1)
                continue
            end
            if nf === nothing; nf = _nfactors(u); end
            if nf > ix.maxfactors[i]               # too many factors: see _max_factors
                INDEX_CHECK[] && r.rule(u) !== nothing && Threads.atomic_add!(INDEX_MISSES, 1)
                continue
            end
            if ix.algebraic[i]                     # u isn't algebraic: see _algebraic_rule
                tf === nothing && (tf = _transcendental(u))
                if tf
                    INDEX_CHECK[] && r.rule(u) !== nothing && Threads.atomic_add!(INDEX_MISSES, 1)
                    continue
                end
            end
            if ix.inert[i]                         # inert trig: only for what RUBI deactivates
                deact === nothing && (deact = _function_of_trig_of_linear(u, X))
                deact || continue
            end
            _check_deadline()                      # once per rule tried
            w = r.rule(u)
            if w !== nothing
                w = _s(w)
                st.trace === nothing && (st.done[u] = w)
                return w
            end
        end
    catch err
        (err isa GiveUp && !err.limit && !isequal(v, u) && isequal(_s(err.integrand), u)) || rethrow()
    finally
        cand = st.cand
        st.cand = cand0
        st.depth = old
        pop!(st.stack)
        pop!(st.keys)
        sub = st.cycle_low                         # cycles back to u or below: internal
        st.cycle_low = sub < pos ? min(low, sub) : low
    end
    # no rule integrates u: remembered for the rest of this integration, unless a cycle
    # back to an integrand above u (one being integrated when u was reached) cut a branch
    cand === nothing || (st.partial[u] = _s(cand))
    if isequal(v, u) && (w = @something(_frac_power_int(u, depth), _root_denominator_int(u, depth), _mixed_root_int(u, depth), Some(nothing))) !== nothing
        st.trace === nothing && (st.done[u] = w)
        return w
    end
    if isequal(v, u)
        sub >= pos && push!(st.failed, u)
        return _inert_int(u)
    end
    w = _int(v, depth + 1)
    # left with an integral: u's own partial result (a rule's) is kept and Int(u) given, so
    # that it is the one filled in (6.6.1 #13: x/(csc(ix) sqrt(i csc(ix))) is reduced by a
    # rule to x/csc(ix)^(3/2) and then by parts; v, with sin(ix) for 1/csc(ix), by none);
    # with none, v's result is u's
    if _has_int(w)
        haskey(st.partial, u) ? (w = _inert_int(u)) : (st.partial[u] = w)
    end
    if v in st.failed
        sub >= pos && push!(st.failed, u)
    elseif st.trace === nothing && !_has_int(w)
        st.done[u] = w
    end
    w
end

"""
    integrate(f, x; rules = load_rules(), trace = false, timeout = Inf, engine = :symjosr)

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

`engine = :base` integrates with the driver of OSRIntegrationBase, the code shared with
SymbolicUtilsOSR, on the same rules (`onbase.jl`). It is to replace this one.
"""
function integrate(f, x::Sym; rules::RuleSet = load_rules(), trace::Bool = false, timeout::Real = Inf, engine::Symbol = :symjosr)
    engine === :base && return OnBase.integrate(f, x, OnBase.rules(rules); timeout, trace)
    engine === :symjosr || throw(ArgumentError("integrate: engine $(repr(engine)) is not :symjosr or :base"))
    g = subs(_s(f), x => X)
    steps = OSRRule[]
    status = :integrated
    v = try
        Base.ScopedValues.with(() -> _limited(() -> _int(g, 0), timeout), _CALL => _new_call(rules, trace ? steps : nothing, timeout))
    catch err
        _timedout(err) ? (status = :timeout) : err isa GiveUp || err isa Cycle ? (status = :unevaluated) : rethrow()
        nothing
    end
    if v === nothing || _has_int(v)
        status === :integrated && (status = :unevaluated)
        v = nothing
    else
        v = subs(_tidy_result(v), X => x)
    end
    trace ? (result = v, steps = steps, status = status) : v
end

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
