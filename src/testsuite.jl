# Running the OSR test problems (tests/ in the Integration tree) against the rules.

"""
    read_osr(n; free = true) -> Sym

The SymJ value of an OSR expression, as found in a test problem: names not bound are
symbols, and `x` is the integration variable.
"""
read_osr(n; free::Bool = true) = _s(ev(n, Ctx(Dict{Symbol,Any}(), 0, free)))

# d/dx r == f, numerically at a few points: parameters and x distinct rationals ±n/997
# with n/997 in (0.3, 1.7), so not 1 or each other, where integrands are often singular.
# A point where either side is infinite or can't be evaluated is a singularity, not a
# disagreement, and is replaced. The points depend only on f, so a problem gets the
# same verdict every run.
#
# Branch cuts can make the two sides differ where the answer is right. So first only
# fair points are used: every base of a non-integer power, in r and in f, positive, and
# every ₂F₁ argument off its cut z ≥ 1 (values positive at first, then of either sign:
# an argument such as b x/a + 1 is above 1 for all positive values). Disagreement at a
# fair point is "wrong". When too few fair points turn up in this range of values
# (asin(2x - 5) needs 2 < x < 3), points need only keep the ₂F₁s off their cuts. Some
# answers have no such point, as z > 1 for all real values (csc(x)^2, 4.1.0 #343), or
# only ones where the other factors' branches disagree (1.1.3.2 #2989). Those get a last
# try at any points: SymJ's value on the cut is the one from below, where 1 - z has the
# argument π as it has in (1 - z)^n (SymJ #341, #343).
#
# Hypergeometric functions are evaluated by SymJ's slow careful pFq, not
# HypergeometricFunctions, which can be wrong near special values (Inf for
# ₂F₁(30, 60; 125; -3.1), -4.5e150 for ₃F₂(1, 2, 3; 4, 5; 1)), with its values remembered
# for the check (SymJ.with_accurate_hypergeometric). Only here; plain evaluation keeps the
# fast one. The careful pFq can go to 4,096 bits for a Float64 value, so the check runs
# under a time limit: a point whose value takes longer than _EVAL_TIME is passed over like
# one that can't be evaluated, and a check that takes longer than _VERIFY_TIME in all is a
# SymJ.TimeLimitExceeded, not a verdict.
const _EVAL_TIME = 2.0                # seconds, one value
const _VERIFY_TIME = 30.0             # seconds, the whole check
function _verify(r::Sym, f::Sym; points = 3)
    SymJ.with_accurate_hypergeometric() do
        SymJ.with_time_limit(_VERIFY_TIME) do
            v = _verify_hyp(r, f; points)
            # (the limit's exception is caught at each point, so ask whether it passed)
            SymJ.time_remaining_before_limit() > 0 || throw(SymJ.TimeLimitExceeded(_VERIFY_TIME))
            v
        end
    end
end

function _verify_hyp(r::Sym, f::Sym; points = 3)
    f, r = _concrete_functions(f, r)            # f(x), f'(x): as concrete functions
    d = diff(r, X) - f
    syms = sort!(collect(SymJ.free_symbols(d) ∪ SymJ.free_symbols(f) ∪ Set([X])); by = string)
    zs = _hyp_args!(Sym[], r)
    bs = unique!(_frac_bases!(_frac_bases!(Sym[], r), f))
    floats = _has_special(r) || _has_special(f)
    v = _verify_at(d, f, syms, zs, bs, points, Random.Xoshiro(hash(string(f))), true, floats)
    v === nothing || return v
    anywhere(zs) = _verify_at(d, f, syms, zs, Sym[], points, Random.Xoshiro(hash(string(f))), false, floats) === true
    anywhere(zs) || (!isempty(zs) && anywhere(Sym[]))
end

# A disagreement in floats is confirmed at the exact point: a long answer can lose most
# of its digits to cancellation (4.1.7 #230, sin^8/(a - b sin^4)^3: d/dx r - f was 5e-6
# in floats against f = 14, and is 0). SymJ's N raises its precision until the value is
# certain, which can take long (see _verify_at), so it is limited; a point it doesn't
# settle in time stays a disagreement.
const _EXACT_TIME = 2.0               # seconds
function _exact_zero(d, qs)
    # (with the plain pFqs: N raises its precision until the value is certain, and the
    # careful pFq made it 20–40 times slower, past the limit: 4.1.2.2 #87, where d is
    # -4.3e-7 in floats near z = 1 and N settles it as 0 in 0.05 s)
    v = try
        Base.ScopedValues.with(SymJ._ACCURATE_HYPERGEOMETRIC => false) do
            SymJ.with_time_limit(() -> N(subs(d, qs...)), _EXACT_TIME)
        end
    catch err
        err isa InterruptException && rethrow()
        return false
    end
    v isa Number && abs(v) <= 1e-20       # N gives 0.0 (or a tiny value) for an exact zero
end

# a function other than log: evaluated at floats (see _verify_at)
_has_special(e::Sym) = (isfn(e) && fnname(e) !== :log) ||
    anychild(_has_special, e)

# true (agreement at `points` points), false (a disagreement), or nothing (too few
# points). `fair`: values positive for the first tries, then of either sign; otherwise
# positive until a point puts a ₂F₁ on its cut.
function _verify_at(d, f, syms, zs, bs, points, rng, fair, floats)
    good, signed = 0, false
    for i in 1:(fair ? 20 : 12) * points
        fair && (signed = i > 2points)
        vs = Random.randperm(rng, 1400)[1:length(syms)] .+ 299
        # exact for rational expressions and logs, so that large cancellations (rational
        # answers with (b c - a d)^-8) are exact; floats otherwise: SymJ's N at exact
        # arguments raises its BigFloat precision until the value is certain, which took
        # ~10 s for a ₂F₁ and did not finish for incomplete gammas of complex arguments,
        # or for sqrt(a + b asin(c x)) where c x > 1
        qs = [s => Sym((signed && rand(rng, Bool) ? -v : v) // 997) for (s, v) in zip(syms, vs) if v != 997]
        ps = floats ? [s => Sym(Float64(numval(v))) for (s, v) in qs] : qs
        length(ps) == length(syms) || continue
        all(b -> _positive_at(b, ps, floats), bs) || continue
        any(z -> _on_cut(z, ps, floats), zs) && (signed = true; continue)
        dv = try _num(subs(d, ps...), floats) catch; continue end
        fv = try _num(subs(f, ps...), floats) catch; continue end
        dv isa Number && fv isa Number || return false
        isfinite(dv) && isfinite(fv) || continue
        abs(dv) <= 1e-8 * (1 + abs(fv)) || (floats && _exact_zero(d, qs)) || return false
        (good += 1) == points && return true
    end
    nothing
end

# the last arguments (z) of the ₂F₁s in e
function _hyp_args!(out, e::Sym)
    isfn(e, :_₂F₁) && push!(out, fnargs(e)[end])
    eachchild(a -> _hyp_args!(out, a), e)
    out
end

# the bases of the powers in e with an exponent that is not an integer
function _frac_bases!(out, e::Sym)
    if ispow(e)
        _isinteger(powexp(e)) || push!(out, powbase(e))
    elseif isprod(e)
        for (b, x) in factorpairs(e)
            _isinteger(x) || push!(out, b)
        end
    end
    eachchild(a -> _frac_bases!(out, a), e)
    out
end

# the value of e: at floats, SymJ's plain complex evaluation; N would certify it (a tiny
# imaginary part sent N to 512- and 2048-bit evaluations that did not finish)
_num(e::Sym, floats::Bool) = SymJ.with_time_limit(() -> floats ? SymJ._evalc(e) : N(e), _EVAL_TIME)

# b at the point ps is a positive real number
function _positive_at(b::Sym, ps, floats = false)
    v = try _num(subs(b, ps...), floats) catch; return false end
    v isa Number && isfinite(v) || return false
    abs(imag(v)) <= 1e-12 * (1 + abs(v)) && real(v) > 0
end

# z at the point ps is on ₂F₁'s branch cut, [1, ∞), or can't be evaluated
function _on_cut(z::Sym, ps, floats = false)
    v = try _num(subs(z, ps...), floats) catch; return true end
    v isa Number || return true
    abs(imag(v)) <= 1e-12 * (1 + abs(v)) && real(v) >= 1 - 1e-12
end

"""
    test_problems(; files, rules = load_rules(), timeout = 5.0, verbose = false, engine = :symjosr)

Integrate the OSR test problems of the test files whose path contains one of `files`,
and sort them into `:verified` (an antiderivative, checked by differentiating it
numerically), `:wrong` (an answer whose derivative is not the integrand),
`:unevaluated` (no answer), `:unintegrable` (no answer, and none from RUBI either: its
expected result is `Unintegrable[...]` or `CannotIntegrate[...]`), `:timeout` and `:error`.
Gives the counts and, per problem, `(file, id, status, integrand, result)`.
"""
function test_problems(; files, rules::RuleSet = load_rules(), timeout::Real = 5.0, verbose::Bool = false, engine::Symbol = :symjosr)
    root = joinpath(rules_dir(), "tests")
    out = NamedTuple[]
    counts = Dict(s => 0 for s in (:verified, :wrong, :unevaluated, :unintegrable, :timeout, :error, :skipped))
    for (d, _, fs) in walkdir(root), f in sort(fs)
        endswith(f, ".json") || continue
        rel = _relpath(joinpath(d, f), root)
        any(s -> occursin(s, rel), files) || continue
        for t in JSON.parsefile(joinpath(d, f))["tests"]
            status, u, r = :skipped, nothing, nothing
            if t["variable"] == "x"
                status, u, r = _run_problem(t["expression"], rules, timeout; expected = get(t, "expected_result", nothing), engine)
            end
            counts[status] += 1
            push!(out, (file = rel, id = t["id"], status = status, integrand = u, result = r))
            verbose && status !== :verified && println(rpad(string(status), 12), rel, " #", t["id"], ": ", u, "  =>  ", r)
        end
    end
    (counts = counts, problems = out)
end

function _run_problem(expr, rules, timeout; expected = nothing, engine::Symbol = :symjosr)
    u = try
        read_osr(expr)
    catch
        return (:error, nothing, nothing)
    end
    e = expected === nothing ? nothing : (try read_osr(expected) catch; nothing end)
    res = _check(u, rules, timeout; expected = e isa Sym ? e : nothing, engine)
    first(res) === :unevaluated && _rubi_unintegrable(expected) && return (:unintegrable, res[2], res[3])
    res
end

# RUBI's expected result has Unintegrable[...] or CannotIntegrate[...] (an OSR expression):
# RUBI gave no antiderivative either. 622 of the 712 problems left unevaluated after #81 are
# of this kind; an answer for one is still checked as usual.
_rubi_unintegrable(e) = e isa AbstractVector && !isempty(e) &&
    (e[1] in ("Unintegrable", "CannotIntegrate") || any(_rubi_unintegrable, @view e[2:end]))

# integrate u (in the integration variable X) with the rules, within timeout seconds, and
# check the answer: (status, u, result), status one of :verified, :wrong, :unevaluated,
# :timeout, :error. With an expected antiderivative (the test problem's), an answer that
# differs from it by a constant is verified (_formal_match); otherwise, or when that is
# not shown, the answer's derivative is compared with u numerically (_verify).
function _check(u::Sym, rules, timeout; expected::Union{Sym,Nothing} = nothing, engine::Symbol = :symjosr)
    r = try
        if engine === :base
            v = integrate(u, X; rules, timeout, engine, trace = true)
            v.status === :timeout && return (:timeout, u, nothing)
            v.result
        else
            Base.ScopedValues.with(() -> _limited(() -> _int(u, 0), timeout), _CALL => _new_call(rules, nothing, timeout))
        end
    catch err
        err isa InterruptException && rethrow()
        _timedout(err) && return (:timeout, u, nothing)
        err isa GiveUp || err isa Cycle ? nothing : return (:error, u, sprint(showerror, err)[1:min(end, 200)])
    end
    (r === nothing || _has_int(r)) && return (:unevaluated, u, r)
    # the answer integrate gives, hyperbolic functions back from trig ones of i w: float
    # noise in csc(i w + π/2) (0.797 - 3e-17 i) put the base of a sqrt below the cut and
    # flipped its sign (6.5.3 #131)
    engine === :base || (r = _tidy_result(r))
    ok = expected !== nothing && (try _formal_match(r, expected) catch; false end)
    ok || (ok = try
        _verify(r, u)
    catch err
        err isa SymJ.TimeLimitExceeded && return (:timeout, u, r)     # (the check, not the integration)
        false
    end)
    ok || (ok = expected !== nothing && (try _const_diff(r, expected, u) || _const_diff(r, expected, u; real_u = true) catch; false end))
    (ok ? :verified : :wrong, u, r)
end

# r and e differ by a constant, shown symbolically: r == e, or r - e is free of x after
# expansion, after trig functions of an imaginary argument are written as hyperbolic ones
# (Mathematica's automatic Cot[I u] = -I Coth[u]: RUBI's answers have the hyperbolic
# form), after cancellation, or its derivative expands to 0. RUBI's expected answers
# (atanh(exp(a + b x)), polylogs of exp(a + b x), …) can fail the numeric check, whose
# points fall on their branch cuts; an answer equal to one of them up to a constant is as
# good as RUBI's. (No simplify: on AppellF1 answers with fractional powers it took
# minutes.) The whole comparison runs under a time limit (SymJ.with_time_limit): cancel's
# gcd took minutes on some answers whatever its method (1.2.2.7 #5: 50 s with :auto,
# 0.2 s with :zippel; #21 past 330 s with each). Before that, cancel and the expansion of
# the derivative are skipped when SymJ estimates the expansions large, which is cheaper
# than waiting out the limit: past it cancel puts the terms over a common denominator
# (_together_lcm), and it expands the denominator (1.2.1.5 #13: a product estimated at
# 4e8 terms). When the limit or an estimate stops it, the numeric check decides.
const _FORMAL_EXPAND_LIMIT = 10^5    # terms, by SymJ.estimate_expand_size (cancel's own limit)
const _FORMAL_TIME = 3.0             # seconds
function _formal_match(r::Sym, e::Sym)
    try
        SymJ.with_time_limit(() -> _formal_match_steps(r, e), _FORMAL_TIME)
    catch err
        err isa SymJ.TimeLimitExceeded && return false
        rethrow()
    end
end
function _formal_match_steps(r::Sym, e::Sym)
    isequal(r, e) && return true
    t = expand(r - e); has(t, X) || return true
    t = expand(_imag_to_hyp(_unshift(r)) - _imag_to_hyp(_unshift(e))); has(t, X) || return true
    any(p -> SymJ.estimate_expand_size(p) > _FORMAL_EXPAND_LIMIT, SymJ.numer_denom(t)) && return false
    t = cancel(t); has(t, X) || return true
    d = diff(t, X)
    SymJ.estimate_expand_size(d) > _FORMAL_EXPAND_LIMIT && return false
    iszero(expand(d))
end

# sin(i u) = i sinh(u), cos(i u) = cosh(u), tan(i u) = i tanh(u), cot(i u) = -i coth(u),
# sec(i u) = sech(u), csc(i u) = -i csch(u), for u free of i
const _IMAG_HYP = Dict(:sin => (:sinh, 1), :cos => (:cosh, 0), :tan => (:tanh, 1),
                       :cot => (:coth, -1), :sec => (:sech, 0), :csc => (:csch, -1))
_has_i(u::Sym) = !isreal(nodenum(u)) || (issum(u) && !all(isreal, termcoefs(u))) ||
    (ispow(u) && _negroot(powbase(u), powexp(u))) ||
    (isprod(u) && any(((b, k),) -> _negroot(b, k), factorpairs(u))) ||
    anychild(_has_i, u)
function _imag_to_hyp(u::Sym)
    isatom(u) && return u
    v = mapparts(_imag_to_hyp, u)
    if isfn1(v, _IMAG_HYP)
        w = expand(fnarg(v) / Sym(im))
        if !_has_i(w)
            h, k = _IMAG_HYP[fnname(v)]
            return Sym(im)^k * apply_function(h, Sym[w])
        end
    end
    # the integrals: Ci(i w) = Chi(w) + iπ/2 (Re w > 0), Si(i w) = i Shi(w), Chi(i w) =
    # Ci(w) + iπ/2, Shi(i w) = i Si(w)
    if isfn1(v, (:cosint, :sinint, :coshint, :sinhint))
        w = expand(fnarg(v) / Sym(im))
        if !_has_i(w)
            fnname(v) === :cosint && return apply_function(:coshint, Sym[w]) + Sym(im) * SymJ.PI / 2
            fnname(v) === :sinint && return Sym(im) * apply_function(:sinhint, Sym[w])
            fnname(v) === :coshint && return apply_function(:cosint, Sym[w]) + Sym(im) * SymJ.PI / 2
            return Sym(im) * apply_function(:sinint, Sym[w])
        end
    end
    v
end

# r - e is the same at several values of x (the parameters fixed), numerically: for
# answers that evaluate, in forms the formal check does not relate to RUBI's (erf of
# (-1)^(1/4) z where RUBI has Fresnel integrals), and whose derivative fails the
# numeric check. Values as in _verify, n/997 in (0.3, 1.7), for two choices of the
# parameters, four values of x each. With `real_u`, only values of x at which the
# integrand u is real: an inverse function's answers can differ by a constant that
# changes where its argument leaves the real domain (atanh(c x^2) at c x^2 = 1: 7.3.2 #95,
# acosh(c x) at c x = 1: 7.2.4b #26), and differ by more than a constant outside it
# (asin(c x) for c x > 1: 5.1.4a #200), so x is kept where u, the function integrated, is.
function _const_diff(r::Sym, e::Sym, u::Sym; params = 2, xs = 4, real_u = false)
    (u, r), e = _concrete_functions(u, r), last(_concrete_functions(u, e))  # u's unknown functions
    d = r - e
    syms = sort!(collect(setdiff(SymJ.free_symbols(d), Set([X]))); by = string)
    rng = Random.Xoshiro(hash(string(e)))
    sets = 0
    for _ in 1:4params
        ps = [s => Sym(Float64(v) / 997) for (s, v) in zip(syms, Random.randperm(rng, 1400)[1:length(syms)] .+ 299)]
        vals = ComplexF64[]
        for _ in 1:(real_u ? 12 : 4)xs
            xv = Sym(Float64(rand(rng, 300:1700)) / 997)
            if real_u
                uv = try SymJ._evalc(subs(u, ps..., X => xv)) catch; continue end
                uv isa Number && isfinite(uv) && abs(imag(uv)) <= 1e-12 * (1 + abs(uv)) || continue
            end
            rv = try SymJ._evalc(subs(r, ps..., X => xv)) catch; continue end
            ev_ = try SymJ._evalc(subs(e, ps..., X => xv)) catch; continue end
            rv isa Number && ev_ isa Number && isfinite(rv) && isfinite(ev_) || continue
            dv = rv - ev_
            isempty(vals) || abs(dv - vals[1]) <= 1e-8 * (1 + abs(rv) + abs(ev_)) || return false
            push!(vals, dv)
            length(vals) == xs && break
        end
        length(vals) == xs && (sets += 1) == params && return true
    end
    false
end
