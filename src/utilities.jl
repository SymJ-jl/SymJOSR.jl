# RUBI's utility functions used on the right side of rules. RUBI's versions also choose
# the *form* of an answer (Simp, ExpandIntegrand, ...); these first versions keep the
# value and leave the form to SymJ's canonical form, so an answer may look different
# from RUBI's optimal one while being equal to it. Each approximation is marked.

using SymJ: expand, cancel, apart, subs

# giving up: Unintegrable[u, x] and CannotIntegrate[u, x] stop the integration
struct GiveUp <: Exception
    integrand::Any
    limit::Bool               # the depth limit, which stops the whole integration
end
GiveUp(u) = GiveUp(u, false)

FUNCS["Unintegrable"] = (u, x) -> throw(GiveUp(u))
FUNCS["CannotIntegrate"] = (u, x) -> throw(GiveUp(u))

# Int[u, x]: integrate, recursively
SPECIAL["Int"] = (as, c) -> begin
    u = _s(ev(as[1], c))
    v = ev(as[2], c)
    v == X || throw(OSRError("Int in a variable other than x"))
    _int(u, c.depth + 1)
end
# IntHide[u, x]: Int, with its steps hidden when RUBI shows steps
SPECIAL["IntHide"] = SPECIAL["Int"]
# IntegralFreeQ[u]: u has no integral left. Its argument is an IntHide in 3.3 #50 (the
# integral tried first): an Unintegrable there makes it false, where in a guard it would
# stop the whole integration (guards_hold rethrows GiveUp).
SPECIAL["IntegralFreeQ"] = function (as, c::Ctx)
    length(as) == 1 || throw(OSRError("IntegralFreeQ: arity"))
    v = try
        ev(as[1], c)
    catch err
        err isa GiveUp && !err.limit && return false
        rethrow()
    end
    !(v isa Sym && _has_int(v))
end

# substitution: Subst[u, x, v] and Subst[u, x -> v]
FUNCS["Rule"] = (a, b) -> (_s(a) => _s(b))
FUNCS["Subst"] = function (u, a, b = nothing)
    p = b === nothing ? a : (_s(a) => _s(b))
    _subst(_s(u), _s(p.first), _s(p.second))
end
# RUBI's SubstAux[F[a x^m], x, b x^n] (m > 0, n < 0 integers, F an inverse trig or
# hyperbolic function): the reciprocal function, G[x^(-m n)/(a b^m)], not F[a b^m x^(m n)]
# (ArcSin[a/x] -> ArcCsc[x/a]). The two differ on the branch cut: 7.5.1 #99 goes x -> 1/x
# and ArcSin[1/(c x)] was wrong for 0 < c x < 1 where RUBI's ArcCsc[c x] is right.
const _RECIPROCAL_INVERSE = Dict(:asin => :acsc, :acos => :asec, :atan => :acot, :acot => :atan,
    :asec => :acos, :acsc => :asin, :asinh => :acsch, :acosh => :asech, :atanh => :acoth,
    :acoth => :atanh, :asech => :acosh, :acsch => :asinh)
function _subst(u::Sym, x::Sym, v::Sym)
    x.kind == SymJ.SYMBOL || return subs(u, x => v)
    mv = FUNCS["NonfreeFactors"](v, x); bv = FUNCS["FreeFactors"](v, x)
    n = isequal(mv, x) ? SymJ.ONE : (mv.kind == SymJ.POW && isequal(mv.args[1], x) ? mv.args[2] : nothing)
    (n !== nothing && _isinteger(n) && _rat(n) < 0) || return subs(u, x => v)
    T = Sym(:𝓉)
    reps = Pair{Sym,Sym}[]
    walk(w) = begin
        if w.kind == SymJ.FN && haskey(_RECIPROCAL_INVERSE, w.name) && length(w.args) == 1
            z = w.args[1]
            mz = FUNCS["NonfreeFactors"](z, x); az = FUNCS["FreeFactors"](z, x)
            m = isequal(mz, x) ? SymJ.ONE : (mz.kind == SymJ.POW && isequal(mz.args[1], x) ? mz.args[2] : nothing)
            if m !== nothing && _isinteger(m) && _rat(m) > 0
                G = _RECIPROCAL_INVERSE[w.name]
                push!(reps, w => apply_function(G, Sym[T^(-m * n) / (az * bv^m)]))
                return
            end
        end
        w.kind in (SymJ.ADD, SymJ.MUL, SymJ.POW, SymJ.FN) && foreach(walk, w.args)
    end
    walk(u)
    isempty(reps) && return subs(u, x => v)
    subs(subs(subs(u, reps...), x => v), T => x)
end

# simplification: the value is kept, the form is SymJ's (approximate)
FUNCS["Simp"] = (u, x = nothing) -> _s(u)
FUNCS["Dist"] = (u, v, x = nothing) -> _s(u) * _s(v)
FUNCS["Simplify"] = u -> SymJ.simplify(_s(u))
FUNCS["FullSimplify"] = u -> SymJ.simplify(_s(u))
FUNCS["Together"] = u -> cancel(_s(u))
FUNCS["Cancel"] = u -> cancel(_s(u))
FUNCS["Expand"] = (u, x = nothing) -> expand(_s(u))
FUNCS["SimplifyIntegrand"] = (u, x) -> _simplify_integrand(_s(u))
FUNCS["ActivateTrig"] = u -> _s(u)
FUNCS["DeactivateTrig"] = (u, x = nothing) -> _s(u)
FUNCS["Numerator"] = u -> numerator(_s(u))
FUNCS["Denominator"] = u -> denominator(_s(u))
function _simplify_integrand(u)
    v = _join_linear_powers(u)
    v === nothing || return v
    w = _simplify_integrand1(u)
    # the trig functions of v + k π/2 as functions of v, when that is simpler: otherwise
    # DeactivateTrig's forms are kept (always unshifting made 4.2.9 #8's tan(x/2) trials
    # of 4.7.5 #72 four times as long)
    u2 = _unshift_trig(u)
    isequal(u2, u) && return w
    w2 = _simplify_integrand1(u2)
    leafcount(w2) < leafcount(w) ? w2 : w
end
function _simplify_integrand1(u)
    v = cancel(u)
    w = leafcount(v) <= leafcount(u) ? v : u
    w = _perfect_power_bases(w)
    v = _rationalize_conjugate(w)
    v === nothing || return v
    _has_sin_cos(w) ? _trig_ratios(w) : w
end
# Mathematica's Simplify also clears a sum with a square root from a denominator when its
# conjugate makes it simpler: with s = sqrt(x^2 - x), (4x - 1)^2 - 16 s^2 is 8x + 1, and
# u'/u for u = 4s + 4x - 1 is (4x + 2 + 4s)/(s (8x + 1)), as the log(1 + 8x) of RUBI's
# answers shows (3.5 #101-#104, #106, #107, by parts). Here for a factor A + B sqrt(Q) of the
# denominator (A, B, Q polynomials in x) when A^2 - B^2 Q has a lower degree than A^2,
# with Q the only radicand, and only when the result is no larger than u; else nothing.
function _rationalize_conjugate(u::Sym)
    u.kind == SymJ.MUL || u.kind == SymJ.POW || return nothing
    fs = u.kind == SymJ.MUL ? zip(u.args, u.exps) : ((u.args[1], u.args[2]),)
    any(((b, e),) -> b.kind == SymJ.ADD && _isinteger(e) && _rat(e) < 0 && !isempty(_sqrt_radicands!(Sym[], b)), fs) ||
        return nothing
    qs = unique(_sqrt_radicands!(Sym[], u))
    length(qs) == 1 || return nothing
    Q = only(qs)
    FUNCS["PolynomialQ"](Q, X) || return nothing
    σ, r = Sym(:𝓈), sqrt(Q)
    n, d = SymJ.numer_denom(u)
    n, d = subs(n, r => σ), subs(d, r => σ)
    (isempty(_sqrt_radicands!(Sym[], n)) && isempty(_sqrt_radicands!(Sym[], d))) || return nothing
    # only the sums with σ are multiplied out (P over D); the other factors stay as they are
    facs(w) = w.kind == SymJ.MUL ? collect(zip(w.args, w.exps)) : w.kind == SymJ.POW ? [(w.args[1], w.args[2])] : [(w, SymJ.ONE)]
    sums(f, k) = f.kind == SymJ.ADD && has(f, σ) && _isinteger(k) && _rat(k) > 0
    dg(p) = length(something(_coeffs(expand(p), X), ())) - 1
    P, D, rest = SymJ.ONE, SymJ.ONE, n / d
    for (f, k) in facs(d)
        sums(f, k) || continue
        cs = _coeffs(f, σ)
        (cs !== nothing && length(cs) == 2 && all(c -> FUNCS["PolynomialQ"](c, X), cs)) || continue
        A, B = cs
        Δ = expand(A^2 - B^2 * Q)
        (!iszero(Δ) && dg(Δ) < dg(A^2)) || continue
        P, D, rest = P * (A - B * σ)^k, D * Δ^k, rest * f^k
    end
    isone(P) && return nothing
    for (f, k) in facs(n)
        sums(f, k) && ((P, rest) = (P * f^k, rest / f^k))
    end
    cs = _coeffs(expand(P), σ)                   # σ^2 = Q: P = p0 + p1 σ
    (cs === nothing || any(c -> has(c, σ), cs)) && return nothing
    P = expand(sum((c * Q^((i - 1) ÷ 2) * (iseven(i) ? σ : SymJ.ONE) for (i, c) in enumerate(cs)); init = SymJ.ZERO))
    v = _s(subs(rest * cancel(P / D), σ => r))
    leafcount(v) <= leafcount(u) ? v : nothing
end
# the radicands Q, with x, of the half-integer powers in u
function _sqrt_radicands!(out, u)
    u isa Sym || return out
    half(b, e) = e isa Sym && has(b, X) && _isrational(e) && denominator(_rat(e)) == 2 && push!(out, b)
    if u.kind == SymJ.POW
        half(u.args[1], u.args[2])
    elseif u.kind == SymJ.MUL
        foreach(((b, e),) -> half(b, e), zip(u.args, u.exps))
    end
    foreach(a -> _sqrt_radicands!(out, a), u.args)
    out
end
# Mathematica's Simplify (the start of RUBI's SimplifyIntegrand) factors a polynomial
# that is a power of a linear one: (d^3 + 3 d^2 e x + 3 d e^2 x^2 + e^3 x^3)^m is
# ((d + e x)^3)^m, whose power of a power 9.3 #38 takes apart (2.1 #26); cancel does
# not. A base of a power with an exponent that is not an integer is factored when it is
# lc (x + c/(n lc))^n, of degree n >= 2 with leading and next coefficients lc and c
function _perfect_power_bases(u::Sym, x::Sym = X)
    bs = Sym[]
    _pp_bases!(bs, u, x)
    isempty(bs) && return u
    ps = Pair{Sym,Sym}[]
    for b in unique(bs)
        f = _perfect_power(b, x)
        f === nothing || push!(ps, b => f)
    end
    isempty(ps) ? u : _s(subs(u, ps...))
end
function _pp_bases!(out, e::Sym, x::Sym)
    if e.kind == SymJ.MUL
        for (b, k) in zip(e.args, e.exps)
            b.kind == SymJ.ADD && !_isinteger(k) && push!(out, b)
        end
    elseif e.kind == SymJ.POW
        b = e.args[1]
        b.kind == SymJ.ADD && !_isinteger(e.args[2]) && push!(out, b)
    end
    for a in e.args
        a isa Sym && _pp_bases!(out, a, x)
    end
    out
end
function _perfect_power(b::Sym, x::Sym)
    (has(b, x) && leafcount(b) <= 80 && FUNCS["PolynomialQ"](b, x)) || return nothing
    n = FUNCS["Expon"](b, x)
    n isa Integer || (_isinteger(n) ? (n = Int(_rat(n))) : return nothing)
    2 <= n <= 12 || return nothing
    lc = FUNCS["Coefficient"](b, x, Sym(n)); c = FUNCS["Coefficient"](b, x, Sym(n - 1))
    iszero(expand(b - lc * (x + c / (n * lc))^n)) || return nothing
    f = try SymJ.with_time_limit(() -> factor(b), 1.0) catch err
        (err isa SymJ.TimeLimitExceeded || err isa ErrorException) || rethrow(); return nothing end
    leafcount(f) < leafcount(b) ? f : nothing
end
# g l^n for a polynomial v in x that is one, written out or not, with l linear in x and
# n >= 2: (g, l, n); else nothing
function _linear_power(v::Sym, x::Sym = X)
    has(v, x) || return nothing
    cs = _coeffs(v, x)
    (cs === nothing || length(cs) < 3) && return nothing
    n = length(cs) - 1
    # (a + b x)^n has 2 n c[n] c[n-2] = (n - 1) c[n-1]^2: most polynomials stop here
    iszero(expand(2n * cs[n+1] * cs[n-1] - (n - 1) * cs[n]^2)) || return nothing
    if v.kind == SymJ.ADD
        v = _perfect_power(v, x)
        v === nothing && return nothing
    end
    fs = filter(t -> has(t, x), _factors(v))
    length(fs) == 1 || return nothing
    t = only(fs)
    if t.kind == SymJ.ADD                          # c (a + b x + ...) with c outside
        w = _linear_power(t, x)
        return w === nothing ? nothing : (_s(v / t * w[1]), w[2], w[3])
    end
    (t.kind == SymJ.POW && _isinteger(t.args[2]) && _linear_in(t.args[1], x)) || return nothing
    (_s(v / t), t.args[1], t.args[2])
end
# RUBI's 2.3 rules for F^(a + b v) and u^m F^(c v), v (u) a power of a linear function that is
# written out. Its sources don't define these; this is what the rules need of them.
FUNCS["PowerOfLinearQ"] = (v, x) -> _linear_in(_s(v), _s(x)) || _linear_power(_s(v), _s(x)) !== nothing
FUNCS["NormalizePowerOfLinear"] = function (v, x)
    p = _linear_power(_s(v), _s(x))
    p === nothing ? _s(v) : _s(p[1] * p[2]^p[3])
end
# already (a + b x)^m, up to a constant factor (the rule's b_.)
FUNCS["PowerOfLinearMatchQ"] = function (v, x)
    x = _s(x)
    fs = filter(t -> has(t, x), _factors(_s(v)))
    length(fs) == 1 || return false
    t = only(fs)
    _linear_in(t, x) || (t.kind == SymJ.POW && _linear_in(t.args[1], x) && !has(t.args[2], x))
end
# l^m (g l^n)^p with g l^n written out is g^p l^(m + n p), l linear, m and p integers:
# Mathematica's Simplify finds it, as in 1/((d + e x)^2 (c d^2 + 2 c d e x + c e^2 x^2))
# (1.2.1.2 #1005), and no rule of RUBI's load order does it for an integer p
function _join_linear_powers(u::Sym)
    u.kind == SymJ.MUL || return nothing
    fs = filter(t -> has(t, X), _factors(u))
    length(fs) >= 2 || return nothing
    bs = [t.kind == SymJ.POW ? (t.args[1], t.args[2]) : (t, SymJ.ONE) for t in fs]
    any(((l, m),) -> _isinteger(m) && _linear_in(l, X), bs) || return nothing
    for (i, (b, e)) in enumerate(bs)
        (b.kind == SymJ.ADD && _isinteger(e) && !_linear_in(b, X)) || continue
        p = _linear_power(b, X)
        p === nothing && continue
        for (j, (l, m)) in enumerate(bs)
            (i != j && _isinteger(m) && _linear_in(l, X)) || continue
            r = cancel(p[2] / l)
            has(r, X) && continue
            return _s(u / fs[i] / fs[j] * cancel(p[1] * r^p[3])^e * l^(m + e * p[3]))
        end
    end
    nothing
end
# Trig functions of v + k π/2 as functions of v, when v is the argument of another trig
# function of u and they are not in a sum: DeactivateTrig writes cos(x) as sin(x + π/2),
# and 3.5 #41 (by parts) then had cot(x + π/2) tan(x), which is -tan(x)^2, for
# log(cos(x)) sec(x)^2 (3.5 #182)
const _QUARTER = Dict(:sin => (:cos, 1), :cos => (:sin, -1), :tan => (:cot, -1), :cot => (:tan, -1),
    :sec => (:csc, -1), :csc => (:sec, 1))
function _quarter_shift(w)
    w.kind == SymJ.ADD || return nothing
    for t in _terms(w)
        r = t / SymJ.PI
        (_isrational(r) && _isinteger(2r) && !iszero(r)) || continue
        return (w - t, Int(_rat(2r)))
    end
    nothing
end
function _unshift_trig(u)
    (u isa Sym && _has_trig_function(u)) || return u
    args = Set(a.args[1] for a in _trig_fns!(Sym[], u))
    function un(e)
        e isa Sym || return e
        if e.kind == SymJ.FN && haskey(_QUARTER, e.name) && length(e.args) == 1
            q = _quarter_shift(e.args[1])
            if q !== nothing && q[1] in args
                v, k = q
                f, s = e.name, 1
                for _ in 1:mod(k, 4)
                    g, c = _QUARTER[f]
                    f, s = g, s * c
                end
                return s * apply_function(f, Sym[v])
            end
        end
        # not inside a sum: DeactivateTrig puts a + b cos(x) as a + b sin(x + π/2) on purpose
        (isempty(e.args) || e.kind == SymJ.ADD) ? e : SymJ._rw_parts(un, e)
    end
    un(u)
end
_trig_fns!(out, u) = (u isa Sym && (u.kind == SymJ.FN && haskey(_QUARTER, u.name) && length(u.args) == 1 ? push!(out, u) :
    (foreach(a -> _trig_fns!(out, a), u.args); foreach(a -> _trig_fns!(out, a), u.exps))); out)
_has_trig_function(u) = !isempty(_trig_fns!(Sym[], u))
_has_sin_cos(u) = u isa Sym && ((u.kind == SymJ.FN && (u.name === :sin || u.name === :cos)) ||
    any(_has_sin_cos, u.args) || any(_has_sin_cos, u.exps))

# Mathematica's automatic form of a product of powers of sin and cos of one argument:
# sin^p cos^-q is tan^p sec^(q-p) for p <= q, tan^q sin^(p-q) for p > q (Sin[x]/Cos[x] is
# Tan[x]); cos^p sin^-q likewise with cot and csc. RUBI's SimplifyIntegrand gives its
# rules that form (log(a cos x) by parts leaves -x sin(x)/cos(x), which is -x tan(x) to
# the tangent rules).
function _trig_ratios(u)
    u isa Sym || return u
    isempty(u.args) && return u
    u.kind == SymJ.MUL || return SymJ._rw_parts(_trig_ratios, u)
    fs = Pair{Sym,Sym}[b => e for (b, e) in zip(u.args, u.exps)]
    changed = false
    for i in eachindex(fs), j in eachindex(fs)
        bi, ei = fs[i]; bj, ej = fs[j]
        (bi.kind == SymJ.FN && bj.kind == SymJ.FN && length(bi.args) == 1 && length(bj.args) == 1) || continue
        isequal(bi.args[1], bj.args[1]) || continue
        (_isinteger(ei) && _isinteger(ej) && _rat(ei) > 0 && _rat(ej) < 0) || continue
        pair = (bi.name, bj.name)
        pair in ((:sin, :cos), (:cos, :sin)) || continue
        t, r, l = pair == (:sin, :cos) ? (:tan, :sec, :sin) : (:cot, :csc, :cos)
        p, q = _rat(ei), -_rat(ej)
        v = bi.args[1]
        k = min(p, q)
        fs[i] = apply_function(t, Sym[v]) => Sym(k)
        fs[j] = (p <= q ? apply_function(r, Sym[v]) : apply_function(l, Sym[v])) => Sym(abs(q - p))
        changed = true
    end
    changed || return SymJ._rw_parts(_trig_ratios, u)
    Sym(u.num) * prod((_trig_ratios(b)^e for (b, e) in fs); init = SymJ.ONE)
end

# P(x) (c + d x)^n, P a polynomial and n not a nonnegative integer, as a sum of powers
# of c + d x: P(x) = Σ p_k (c + d x)^k, so the terms are p_k (c + d x)^(n + k). RUBI's
# ExpandLinearProduct, the case its rules expect from Int[ExpandIntegrand[(a + b x)^m
# (c + d x)^n, x], x] with m a positive integer (1.1.1.2 #12): expand + apart leaves
# x^3 sqrt(a + b x) as it is. Nothing when u is not of this form.
function _expand_linear_product(u::Sym)
    u.kind == SymJ.MUL || return nothing
    fs = _factors(u)
    i = findfirst(f -> f.kind == SymJ.POW && FUNCS["LinearQ"](f.args[1], X) && _free(f.args[2], X) &&
                       !(_isinteger(f.args[2]) && _rat(f.args[2]) >= 0), fs)
    i === nothing && return _expand_log_linear_product(u, fs)
    w, n = fs[i].args
    P = prod(fs[j] for j in eachindex(fs) if j != i; init = SymJ.ONE)
    ps = _linear_powers(P, w)
    ps === nothing && return nothing
    sum((ps[k+1] * w^(n + k) for k in 0:length(ps)-1 if !iszero(ps[k+1])); init = SymJ.ZERO)
end
# the polynomial P(x) as Σ p_k w^k, w = c + d x linear with c ≠ 0: [p_0, p_1, ...], or nothing
function _linear_powers(P::Sym, w::Sym)
    (_free(P, X) || !FUNCS["PolyQ"](P, X)) && return nothing
    c, d = FUNCS["Coefficient"](w, X, Sym(0)), FUNCS["Coefficient"](w, X, Sym(1))
    iszero(c) && return nothing          # (d x)^n P(x): plain expansion does it
    y = Sym(:𝓎)
    ps = _coeffs(subs(expand(P), X => (y - c) / d), y)
    (ps === nothing || any(p -> has(p, y) || has(p, X), ps)) && return nothing
    ps
end
# RUBI's ExpandIntegrand[u (a + b x)^m F^v, x], u a polynomial, here for v linear and m not an
# integer: u in powers of a + b x, as above, so that each term is (a + b x)^(m + k) F^v, an
# incomplete gamma function. In powers of x, x (a + b x)^m F^v has no rule for a symbolic m
# (8.6 #179, #180, #188-#191). The coefficients are factored when that is shorter (RUBI's
# SimplifyTerm): (b c - a d)^k/b^k. The sum, or nothing.
function _expand_power_times_exp(u::Sym)
    u.kind == SymJ.MUL || return nothing
    isexp(f) = f.kind == SymJ.POW && _free(f.args[1], X) && has(f.args[2], X) && _linear_in(f.args[2], X)
    fs = _factors(u)
    any(isexp, fs) || return nothing
    F = prod(filter(isexp, fs))
    rest = filter(!isexp, fs)
    i = findfirst(f -> f.kind == SymJ.POW && _linear_in(f.args[1], X) && _free(f.args[2], X) && !_isinteger(f.args[2]), rest)
    i === nothing && return nothing
    w, m = rest[i].args
    ps = _linear_powers(prod(rest[j] for j in eachindex(rest) if j != i; init = SymJ.ONE), w)
    (ps === nothing || count(!iszero, ps) < 2) && return nothing
    short(p) = (f = FUNCS["Factor"](p); leafcount(f) < leafcount(p) ? f : p)
    sum(short(ps[k+1]) * w^(m + k) * F for k in 0:length(ps)-1 if !iszero(ps[k+1]))
end
# RUBI's ExpandLinearProduct[v, u, a, b, x], u a polynomial in x: v u as Σ v p_k (a + b
# x)^k, p_k the coefficients of u with x -> (x - a)/b (CoefficientList), each simplified
# (SimplifyTerm). 2.3 #29, Int[u F^(a + b (c + d x)^n)] with u a polynomial, then has
# (c + d x)^k F^(e/(c + d x)) for (a + b x)^2 F^(e/(c + d x)) (2.3 #403); expanded in x,
# x F^(e/(c + d x)) has no rule. Unlike _linear_powers, a = 0 is allowed, as RUBI's.
FUNCS["ExpandLinearProduct"] = function (v, u, a, b, x)
    v, u, a, b = _s(v), _s(u), _s(a), _s(b)
    # otherwise (its rules' constraints rule it out) v u unexpanded, as RUBI's undefined case
    (FUNCS["PolyQ"](u, X) && _free(a, X) && _free(b, X) && !iszero(b)) || return v * u
    y = Sym(:𝓎)
    ps = _coeffs(expand(subs(u, X => (y - a) / b)), y)
    (ps === nothing || any(p -> has(p, y) || has(p, X), ps)) && return v * u
    sum((v * SymJ.simplify(p) * (a + b * X)^(k - 1) for (k, p) in enumerate(ps) if !iszero(p)); init = SymJ.ZERO)
end
# RUBI's ExpandIntegrand[u (a + b Log[c (d (e + f x)^p)^q])^n, x], u a polynomial:
# ExpandLinearProduct, u in powers of e + f x, each term with the power of the sum, so
# that x (a + b log(c (d + e x)^n))^(5/2) is (d + e x)/e (...)^(5/2) - d/e (...)^(5/2) and
# each has its rule (3.3 #13, then the substitution x -> d + e x).
function _linear_in_log!(out, u)
    u isa Sym || return out
    if u.kind == SymJ.FN && u.name === :log && length(u.args) == 1
        _linear_parts!(out, u.args[1])
    else
        foreach(a -> _linear_in_log!(out, a), u.args)
        foreach(a -> _linear_in_log!(out, a), u.exps)
    end
    out
end
function _linear_parts!(out, u)
    u isa Sym && has(u, X) || return out
    if FUNCS["LinearQ"](u, X)
        push!(out, u)
    else
        foreach(a -> _linear_parts!(out, a), u.args)
        foreach(e -> has(e, X) && push!(out, e), u.exps)    # x in an exponent: not of this form
    end
    out
end
function _expand_log_linear_product(u::Sym, fs)
    # (a + b log(...))^n, or log(...)^n itself (x/log(c (a + b x)), from 3.4 #123)
    logbase(B) = B.kind == SymJ.ADD ? any(t -> has(t, X) && !isempty(_linear_in_log!(Sym[], t)), _terms(B)) :
                 B.kind == SymJ.FN && B.name === :log && !isempty(_linear_in_log!(Sym[], B))
    i = findfirst(f -> f.kind == SymJ.POW && _free(f.args[2], X) &&
                       !(_isinteger(f.args[2]) && _rat(f.args[2]) >= 0) && logbase(f.args[1]), fs)
    i === nothing && return nothing
    base = fs[i].args[1]
    ls = unique(_linear_in_log!(Sym[], base))
    (length(ls) == 1 && (base.kind != SymJ.ADD || all(t -> !has(t, X) || !isempty(_linear_in_log!(Sym[], t)), _terms(base)))) || return nothing
    # x only in the logs' arguments, through the one linear w
    w = only(ls)
    has(subs(base, w => Sym(:𝓌)), X) && return nothing
    P = prod(fs[j] for j in eachindex(fs) if j != i; init = SymJ.ONE)
    ps = _linear_powers(P, w)
    (ps === nothing || length(ps) < 2) && return nothing
    sum((ps[k+1] * w^k * fs[i] for k in 0:length(ps)-1 if !iszero(ps[k+1])); init = SymJ.ZERO)
end

# ExpandIntegrand[u, x], ExpandIntegrand[u, v, x]: a sum of simpler terms. RUBI's has
# many special cases; this expands, and splits a rational function of x into partial
# fractions (approximate: other forms of the terms than RUBI's).
FUNCS["ExpandIntegrand"] = function (as...)
    length(as) == 3 || return _expand_integrand(_s(as[1]))
    # ExpandIntegrand[u, v, x]: as RUBI's DistributeOverTerms, v expanded on its own and
    # each term times u, so that v's own form is seen (log(x)/(x^2 + x + 1): the
    # quadratic split below); when that gives no sum, the product expanded as before
    u, v = _s(as[1]), _s(as[2])
    w = _expand_integrand(v)
    # over the roots of v's binomial or quadratic when u has a function of x or a power
    # with x in the exponent (sin(c + d x), log(x), F^x): a power of a polynomial,
    # (a + b x^4)^p, is done faster by other rules (1.2.2.3 #181)
    if w.kind != SymJ.ADD && _transcendental_in_x(u)
        w2 = _split_roots(v)
        w2 === nothing && (w2 = _split_trinomial(v))
        w2 === nothing || (w = w2)
    end
    w.kind == SymJ.ADD && has(u, X) && return sum(u * t for t in _terms(w); init = SymJ.ZERO)
    # the product expanded when that gives a sum; else u w, as RUBI's DistributeOverTerms
    # (plain expansion multiplied out (d + e x)^-5 in F^(c (a + b x)) (d + e x)^-5, 2.1 #18)
    z = _expand_integrand(u * v)
    z.kind == SymJ.ADD ? z : u * w
end
function _expand_integrand(u::Sym)
    v = _expand_root_denominator(u)
    v === nothing || return v
    v = _expand_sum_power(u)
    v === nothing || return v
    v = _rationalize_sqrt_denominator(u)
    v === nothing || return _expand_integrand(v)
    v = _split_quadratic(u)
    v === nothing || return v
    v = _expand_linear_product(u)
    v === nothing || return v
    # a rational function in partial fractions; when that gives no sum, u as it is: the
    # expanded form of (d + e x)^-5 is 1/(e^5 x^5 + ...), which no rule takes (1.3.3 #11
    # factors it to call ExpandIntegrand[F^(c (a + b x)), (d + e x)^-5, x], 2.1 #18)
    if _is_rational_in_x(u)
        e = expand(u)
        v = try apart(e, X) catch; e end
        return v.kind == SymJ.ADD ? v : e.kind == SymJ.ADD ? e : u
    end
    # RUBI's ExpandExpression, before plain expansion: the rational factors in partial
    # fractions, each term times the other factors (SmartApart[RationalFunctionFactors[u,
    # x]] times NonrationalFunctionFactors[u, x]): sin(x)/(x^3 + x^2) is sin(x)/x^2 -
    # sin(x)/x + sin(x)/(x + 1), each a rule's integrand
    v = _expand_power_times_exp(u)
    v === nothing || return v
    v = _expand_exp_linear(u)
    v === nothing || return v
    v = _expand_algebraic_trinomial(u)
    v === nothing || return v
    v = _expand_rational_factors(u)
    v === nothing || return v
    v = _apart_kernel(u)
    v === nothing || return v
    v = _apart_power(u)
    v === nothing || return v
    v = _expand_exp_linear_powers(u)
    v === nothing ? expand(u) : v
end
# RUBI's ExpandIntegrand[u_^p_., x] (SumQ[u], p a positive integer): a sum stays as it is
# and its power is multiplied out, not put in partial fractions. For (a + c x^4)^p/(d + e
# x^2)^j 1.2.2.3 #55 passes (d/(d^2 - e^2 x^4) - e x^2/(d^2 - e^2 x^4))^j, each term of
# which has a rule with (a + c x^4)^p; apart gave terms over x ± sqrt(-d/e), which have
# none (4.1.7 #423, #424). Only for a sum with x in a denominator (a polynomial is
# expanded below). The sum, or nothing.
function _expand_sum_power(u::Sym)
    b, p = u.kind == SymJ.POW ? (u.args[1], u.args[2]) : (u, SymJ.ONE)
    (b.kind == SymJ.ADD && _isinteger(p) && 0 < _rat(p) <= 12) || return nothing
    ts = _terms(b)
    any(t -> has(SymJ.numer_denom(t)[2], X), ts) || return nothing
    # term by term: expand would multiply out the denominators' powers too
    ws = [SymJ.ONE]
    for _ in 1:Int(_rat(p))
        ws = _terms(_s(sum(w * t for w in ws for t in ts)))
    end
    v = _s(sum(ws))
    v.kind == SymJ.ADD ? v : nothing
end
# RUBI's ExpandIntegrand[u_^m_.*(a_. + c_.*u_^n_)^p_, x] for p = -1, n even, 0 <= m < n and
# m != n/2, as its RationalFunctionExpand uses it on the rational factors of f(x) x^m/(a +
# c x^n): with q = Rt[-a c, 2] and z = x^(n/2), 1/(a + c z^2) = c/(2q) (1/(c z - q) -
# 1/(c z + q)). Partial fractions over the rationals leave x/(x^4 + 1) whole, and no rule
# takes atanh(x) x/(x^4 + 1); over x^2 ± i each term has one (x tanh(x)^(1/2) and the like,
# 6.3.1 #16). Only for f transcendental in x: 1/(a + c x^n) itself has better rules. n = 2
# is _split_quadratic's. The sum, or nothing.
function _split_even_binomial(u::Sym)
    _transcendental_in_x(u) || return nothing
    nu, de = SymJ.numer_denom(u)
    fs = de.kind == SymJ.MUL ? collect(zip(de.args, de.exps)) : [(de, SymJ.ONE)]
    hits = [f for (f, e) in fs if f.kind == SymJ.ADD && isone(e) && has(f, X) && _is_rational_in_x(f)]
    length(hits) == 1 || return nothing
    cs = _coeffs(only(hits), X)
    cs === nothing && return nothing
    n = length(cs) - 1
    (n >= 4 && iseven(n) && !iszero(cs[1]) && all(iszero, cs[2:n])) || return nothing
    rest = _s(u * only(hits))
    # x^m the only other rational factor
    m = SymJ.ZERO
    for (f, e) in (rest.kind == SymJ.MUL ? zip(rest.args, rest.exps) : [(rest, SymJ.ONE)])
        if isequal(f, X) && _isinteger(e)
            m = e
        elseif has(f, X) && _is_rational_in_x(f) && _isinteger(e)
            return nothing
        end
    end
    (0 <= _rat(m) < n && _rat(m) != n // 2) || return nothing
    a, c = cs[1], cs[n+1]
    q, z = FUNCS["Rt"](-a * c, 2), X^(n ÷ 2)
    v = _s(c / (2q) * rest / (c * z - q) - c / (2q) * rest / (c * z + q))
    v.kind == SymJ.ADD ? v : nothing
end
# u = N/b^k (k = 1, 2, ...) with one factor b = A + β sqrt(Q), A and β free of x and A
# nonzero, Q quadratic in x: N/b^(k-1), b, A, β and Q, or nothing
function _root_denominator(u::Sym)
    fs = u.kind == SymJ.MUL ? zip(u.args, u.exps) : u.kind == SymJ.POW ? ((u.args[1], u.args[2]),) : return nothing
    found = nothing
    for (b, e) in fs
        (b.kind == SymJ.ADD && _isinteger(e) && _rat(e) < 0) || continue
        xs = [t for t in _terms(b) if has(t, X)]
        length(xs) == 1 || continue
        β = _s(FUNCS["FreeFactors"](only(xs), X))
        r = _s(only(xs) / β)
        (r.kind == SymJ.POW && isequal(r.args[2], SymJ.ONE / 2)) || continue
        cs = _coeffs(r.args[1], X)
        (cs !== nothing && length(cs) == 3) || continue
        found === nothing || return nothing
        found = (b, _s(b - only(xs)), β, r.args[1])
    end
    found === nothing ? nothing : (_s(u * found[1]), found...)
end
# x0 when A^2 - β^2 Q = -β^2 d (x - x0)^2, else nothing
function _double_root(A::Sym, β::Sym, Q::Sym)
    _, c1, c2 = _coeffs(Q, X)
    x0 = _s(-c1 / (2c2))
    _eq(A^2, β^2 * subs(Q, X => x0)) ? x0 : nothing
end
# 1/(A + β sqrt(Q)) rationalized, (A - β sqrt(Q))/(A^2 - β^2 Q), in an integrand without
# transcendental functions (Charlwood #14's and 1.3.2 #649's kind). RUBI's rule for it below
# needs a power of x in place of A, but its answers to 1.3.2 #673 and Timofeev #287, with
# sqrt(Q)/x - 1/x in them, come from this step. First the numerator's terms: x/(1 + sqrt(1 -
# x^2)) has a substitution, and rationalized too it gives log(x) + atanh(sqrt(1 - x^2)),
# which jumps by πi at 0, where the integrand is regular. Likewise 1/b alone, when A^2 -
# β^2 Q is a square, is left to _root_denominator_int. The expansion, or nothing.
function _expand_root_denominator(u::Sym)
    d = _root_denominator(u)
    (d === nothing || _transcendental_in_x(u)) && return nothing
    N, b, A, β, Q = d
    M = expand(N)
    M.kind == SymJ.ADD && return _s(sum(t / b for t in _terms(M)))
    has(N, X) || _double_root(A, β, Q) === nothing || return nothing
    m = _monomial(N, X)
    m !== nothing && _isinteger(m[2]) && _rat(m[2]) > 0 && isodd(_rat(m[2])) && iszero(_coeffs(Q, X)[2]) && return nothing
    de = factor(expand(A^2 - β^2 * Q))
    iszero(de) ? nothing : _expand_integrand(_s(N * (A - β * sqrt(Q)) / de))
end
# RUBI's ExpandIntegrand[u_./(a_.*x_^n_ + b_.*Sqrt[c_ + d_.*x_^j_]), x] (EqQ[j, 2n]):
# 1/(a x^n + b sqrt(c + d x^(2n))) = (a x^n - b sqrt(c + d x^(2n)))/(-b^2 c + (a^2 - b^2 d)
# x^(2n)), and the result expanded again. A negative integer power of such a sum is
# rationalized factor by factor (Welz #4: 1/(2x + sqrt(x^2 + 1))^2 is (2x - sqrt(x^2 +
# 1))^2/(3x^2 - 1)^2). u with each such factor rationalized, or nothing.
function _rationalize_sqrt_denominator(u::Sym)
    fs = u.kind == SymJ.MUL ? collect(zip(u.args, u.exps)) : u.kind == SymJ.POW ? [(u.args[1], u.args[2])] : return nothing
    changed = false
    out = Sym[]
    for (b, e) in fs
        r = (b.kind == SymJ.ADD && _isinteger(e) && _rat(e) < 0) ? _sqrt_binomial_inverse(b) : nothing
        if r === nothing
            push!(out, b^e)
        else
            changed = true
            push!(out, r^(-e))
        end
    end
    changed || return nothing
    _s((u.kind == SymJ.MUL ? Sym(u.num) : SymJ.ONE) * prod(out))
end
# b = a x^n + β sqrt(c + d x^(2n)) (a, β, c, d, n free of x, c and n nonzero): 1/b
# rationalized, else nothing
function _sqrt_binomial_inverse(b::Sym)
    ts = _terms(b)
    length(ts) == 2 || return nothing
    for (t1, t2) in ((ts[1], ts[2]), (ts[2], ts[1]))
        m = _monomial(t1, X)
        (m === nothing || iszero(m[2])) && continue
        a, n = m
        β = FUNCS["FreeFactors"](t2, X)
        r = FUNCS["NonfreeFactors"](t2, X)
        (r.kind == SymJ.POW && isequal(r.args[2], SymJ.ONE / 2)) || continue
        q = r.args[1]
        ms = q.kind == SymJ.ADD ? _monomials(q, X) : nothing
        (ms === nothing || length(ms) != 2) && continue
        c = get(ms, SymJ.ZERO, nothing)
        c === nothing && continue
        js = [k for k in keys(ms) if !iszero(k)]
        (length(js) == 1 && _eq(js[1], 2n)) || continue
        d = ms[js[1]]
        return (a * X^n - β * r) / (-β^2 * c + (a^2 - β^2 * d) * X^(2n))
    end
    nothing
end
# RUBI's ExpandIntegrand[u_.*(a_+b_.*F_^v_)^m_.*(c_+d_.*F_^v_)^n_, x] (FreeQ[{F, a, b,
# c, d}, x], IntegersQ[m, n], n < 0): (a + b t)^m (c + d t)^n in partial fractions in t,
# then t = F^v, each term times u. 4.7.7 #12 gives Int[ExpandIntegrand[F^(c (a + b x)) (1
# + E)^n/(1 - E)^n, x]] (E = e^(2i(d + e x))) for F^(c (a + b x)) cot(d + e x)^n, and the
# terms F^(c (a + b x))/(1 - E)^k each have their rule (4.7.6 #24); expanded, the powers
# of E merge with F^(c (a + b x)) and the denominator is multiplied out. u with each such
# factor's terms, or nothing.
function _expand_exp_linear_powers(u::Sym)
    u.kind == SymJ.MUL || return nothing
    K = nothing
    lin = Tuple{Sym,Sym}[]                       # the factors (a + b F^v, m)
    rest = Sym(u.num)
    neg = false
    for (f, m) in zip(u.args, u.exps)
        k = f.kind == SymJ.ADD && _isinteger(m) ? _exp_linear_kernel(f) : nothing
        if k === nothing || (K !== nothing && !isequal(k, K))
            rest *= f^m
            continue
        end
        K = k
        push!(lin, (f, m))
        _rat(m) < 0 && (neg = true)
    end
    (neg && length(lin) <= 2) || return nothing
    T = _fresh(1)
    w = prod(subs(f, K => T)^m for (f, m) in lin)
    v = try apart(w, T) catch; return nothing end
    v.kind == SymJ.ADD || return nothing
    sum(rest * subs(t, T => K) for t in _terms(v))
end
# f = a + b F^v (a, b free of x, F^v a power with x only in its exponent, F free of x):
# F^v, else nothing
function _exp_linear_kernel(f::Sym)
    ts = _terms(f)
    length(ts) == 2 || return nothing
    k = nothing
    for t in ts
        _free(t, X) && continue
        k === nothing || return nothing
        r = FUNCS["NonfreeFactors"](t, X)
        (r.kind == SymJ.POW && _free(r.args[1], X) && has(r.args[2], X)) || return nothing
        k = r
    end
    k
end
# RUBI's SmartApart is Mathematica's Apart[u] with no variable given, for which a trig
# function is a variable: sin(x)^2/(b + a sin(x))^2 is 1/a^2 - 2b/(a^2 (b + a sin(x))) +
# b^2/(a^2 (b + a sin(x))^2), each with its rule (4.5.10 #12 gives Int[ExpandIntegrand[(c +
# d x)^m, sin^2/(b + a sin)^2, x]], and 4.1.10 has rules for (c + d x)^m/(a + b sin)^n).
# For a rational function of one trig function with it in the denominator. i is a symbol
# for apart, which does not factor over the Gaussian rationals: x^2/(a x + i b)^2, from
# sinh^2/(b + a sinh)^2, stayed whole (the partial fractions hold for any value of it).
# A logarithm is a variable for Apart too, and x outside the kernel a parameter: Bronstein
# #13's (2 log(x)^2 - log(x) - x^2)/(log(x)^3 - x^2 log(x)) is 1/log(x) + (x - 1)/(2x
# (log(x) - x)) + (x + 1)/(2x (log(x) + x)), li(x) and two logarithms.
const _IOTA = SymJ.Sym(:ι)
const _XPAR = SymJ.Sym(:χ)
function _apart_kernel(u::Sym)
    ks = unique(_apart_kernels!(Sym[], u))
    length(ks) == 1 || return nothing
    w = subs(u, only(ks) => _KERNEL)
    xpar = has(w, X)
    # (with x a parameter, a sum is not taken apart: its terms are already fractions,
    # and putting them together over one denominator first took 0.7 s in 3.3 #197)
    xpar && u.kind == SymJ.ADD && return nothing
    w = subs(xpar ? subs(w, X => _XPAR) : w, _KERNEL => X)
    (_is_rational_in_x(w) && has(SymJ.numer_denom(w)[2], X)) || return nothing
    cx = _has_imaginary(w)
    cx && (w = subs(w, Sym(im) => _IOTA))
    v = try apart(w, X) catch; return nothing end
    v.kind == SymJ.ADD || return nothing
    cx && (v = subs(v, _IOTA => Sym(im)))
    v.kind == SymJ.ADD || return nothing
    v = subs(v, X => only(ks))
    xpar ? subs(v, _XPAR => X) : v
end
# the trig functions and logarithms of u with x in them
function _apart_kernels!(out, u)
    u isa Sym || return out
    if u.kind == SymJ.FN && (u.name in _TRIG || u.name === :log) && has(u, X)
        push!(out, u)
    else
        foreach(a -> _apart_kernels!(out, a), u.args)
        foreach(a -> _apart_kernels!(out, a), u.exps)
    end
    out
end
# RUBI's SmartApart is Mathematica's Apart[u] with no variable given, for which x^n, n a
# symbol, is a variable: 1/((a + c x^(2n)) (d + e x^n)) is e^2/((c d^2 + a e^2) (d +
# e x^n)) + c (d - e x^n)/((c d^2 + a e^2) (a + c x^(2n))), each with its rule (1.2.3.3
# #23 gives Int[ExpandIntegrand[(d + e x^n)^q/(a + c x^(2n)), x]]). For a rational
# function of x^n, n not a number, with x^n in the denominator.
const _XN = SymJ.Sym(:ξ)
function _x_exponents!(out, u)
    u isa Sym || return out
    if u.kind == SymJ.POW && isequal(u.args[1], X)
        push!(out, u.args[2])
    elseif u.kind == SymJ.MUL
        for (a, e) in zip(u.args, u.exps)
            isequal(a, X) ? push!(out, e) : _x_exponents!(out, a)
        end
    elseif isequal(u, X)
        push!(out, SymJ.ONE)
    else
        foreach(a -> _x_exponents!(out, a), u.args)
    end
    out
end
function _apart_power(u::Sym)
    es = unique(_s.(_x_exponents!(Any[], u)))
    any(e -> !_isrational(e), es) || return nothing
    i = findfirst(n -> !_isrational(n) && all(e -> _isinteger(_s(e / n)), es), es)
    i === nothing && return nothing
    n = es[i]
    function rep(e)
        e isa Sym || return e
        e.kind == SymJ.POW && isequal(e.args[1], X) && return _XN^_s(e.args[2] / n)
        if e.kind == SymJ.MUL
            return Sym(e.num) * prod((isequal(a, X) ? _XN^_s(k / n) : rep(a)^k for (a, k) in zip(e.args, e.exps)); init = SymJ.ONE)
        end
        isempty(e.args) ? e : SymJ._rw_parts(rep, e)
    end
    w = rep(u)
    has(w, X) && return nothing
    w = subs(w, _XN => X)
    (_is_rational_in_x(w) && has(SymJ.numer_denom(w)[2], X)) || return nothing
    v = try apart(w, X) catch; return nothing end
    v.kind == SymJ.ADD || return nothing
    subs(v, X => X^n)
end
# (d + e x)/(a + b x + c x^2), b^2 - 4 a c ≠ 0, over the roots of the quadratic, which
# may be complex (RUBI's ExpandIntegrand for this form): with q = sqrt(b^2 - 4 a c) and
# r = (2 c d - b e)/q, (e + r)/(b - q + 2 c x) + (e - r)/(b + q + 2 c x). So
# exp(x)/(x^2 + 1) and log(x)/(x^2 + x + 1) become integrands with linear denominators.
function _split_quadratic(u::Sym)
    _is_rational_in_x(u) || return nothing
    n, d = SymJ.numer_denom(u)
    (has(d, X) && length(_terms(expand(d))) >= 2) || return nothing
    cd, cn = _coeffs(d, X), _coeffs(n, X)
    (cd === nothing || cn === nothing || length(cd) != 3 || length(cn) > 2) && return nothing
    (any(c -> has(c, X), cd) || any(c -> has(c, X), cn)) && return nothing
    a, b, c = cd
    dd, e = cn[1], length(cn) == 2 ? cn[2] : SymJ.ZERO
    disc = expand(b^2 - 4a * c)
    (iszero(c) || iszero(disc)) && return nothing
    # a quadratic that factors over the rationals (c x^2 + b x, c^2 x^2 - 1, (b - 2x)^2)
    # is left to partial fractions: sqrt of its discriminant (b^2) stays unsimplified, and
    # b - sqrt(b^2) is 0 for b > 0 (RUBI's Rt simplifies it)
    f = try factor(d) catch; d end
    (f.kind == SymJ.POW || (f.kind == SymJ.MUL && count(a -> has(a, X), f.args) >= 2)) && return nothing
    q = FUNCS["Rt"](disc, 2)
    r = (2c * dd - b * e) / q
    (e + r) / (b - q + 2c * X) + (e - r) / (b + q + 2c * X)
end

# x^m (a + b x^n)^p or x^m (a + b x + c x^2)^p, p a negative integer, over the roots of
# the binomial or quadratic (RUBI's ExpandIntegrand[(a + b x^n)^p, x], ExpandIntegrand[1/(a
# + b u^n), x] and ExpandIntegrand[u^m (a + b u^n + c u^(2n))^p, x]): for a + b x^n, with
# q = Rt(-a/b, n), the roots are (-1)^(2k/n) q; for a + b x + c x^2, (-b ± Rt(b^2 - 4 a c,
# 2))/(2c). The partial fractions in x - r are found with the roots as symbols, then
# substituted. Used for ExpandIntegrand[u, v, x], where u (sin(c + d x), say) has rules
# for each u/(x - r)^j, and for ExpandTrig, with x standing for a trig function; a
# rational function alone keeps its real partial fractions.
const _ROOTSYMS = [SymJ.Sym(Symbol("ρ", k)) for k in 1:6]
_transcendental_in_x(u) = u isa Sym && has(u, X) &&
    ((u.kind == SymJ.FN && u.name !== :sqrt) || (u.kind == SymJ.POW && has(u.args[2], X)) ||
     (u.kind == SymJ.MUL && any(e -> has(e, X), u.exps)) ||
     any(_transcendental_in_x, u.args))
function _split_roots(v::Sym)
    _is_rational_in_x(v) || return nothing
    nu, de = SymJ.numer_denom(v)
    fs = de.kind == SymJ.MUL ? collect(zip(de.args, de.exps)) :
         de.kind == SymJ.POW ? [(de.args[1], de.args[2])] : [(de, SymJ.ONE)]
    c0 = de.kind == SymJ.MUL ? Sym(de.num) : SymJ.ONE
    B, j, k = nothing, 0, 0
    for (f, e) in fs
        has(f, X) || (c0 *= f^e; continue)
        (_isinteger(e) && _rat(e) > 0) || return nothing
        if isequal(f, X)
            k = Int(_rat(e))
        elseif B === nothing
            B, j = f, Int(_rat(e))
        else
            return nothing
        end
    end
    B === nothing && return nothing
    cs = _coeffs(B, X)
    (cs === nothing || any(c -> has(c, X), cs) || iszero(cs[1])) && return nothing
    n = length(cs) - 1
    (2 <= n <= length(_ROOTSYMS) && n * j <= 12) || return nothing
    cn = _coeffs(nu, X)
    (cn === nothing || any(c -> has(c, X), cn)) && return nothing
    if all(iszero, cs[2:n])                                  # a + b x^n
        a, b = cs[1], cs[n+1]
        q = FUNCS["Rt"](-a / b, n)
        rs = [(Sym(-1))^(Sym(2i // n)) * q for i in 1:n]
    elseif n == 2                                            # a + b x + c x^2
        a, b, c = cs
        disc = expand(b^2 - 4a * c)
        iszero(disc) && return nothing
        f = try factor(B) catch; B end                       # factors over the rationals
        (f.kind == SymJ.POW || (f.kind == SymJ.MUL && count(a -> has(a, X), f.args) >= 2)) && return nothing
        q = FUNCS["Rt"](disc, 2)
        rs = [(-b - q) / (2c), (-b + q) / (2c)]
        b = c
    else
        return nothing
    end
    R = _ROOTSYMS[1:n]
    w = try apart(nu / (X^k * prod((X - r)^j for r in R)), X) catch; return nothing end
    w.kind == SymJ.ADD || return nothing
    w = subs(w, (R[i] => rs[i] for i in 1:n)...)
    w.kind == SymJ.ADD || return nothing
    sum(t / (c0 * b^j) for t in _terms(w); init = SymJ.ZERO)
end

# RUBI's ExpandIntegrand[(a_.+b_.*u_^n_.+c_.*u_^n2_.)^p_, x] and ExpandIntegrand[u_^m_.*
# (a_.+b_.*u_^n_.+c_.*u_^n2_.)^p_, x] (n2 = 2n, p a negative integer, 0 ≤ m < 2n and not
# m = n with p = -1, b^2 - 4 a c nonzero), for u = x and n ≥ 2 (n = 1 is _split_roots'
# quadratic): with q = Rt(b^2 - 4 a c, 2), a + b x^n + c x^(2n) = (b - q + 2c x^n)(b + q +
# 2c x^n)/(4c), and x^m over the product in partial fractions, q kept a symbol while they
# are found. 1/(x^4 - 2x^2 + 2) is over x^2 - 1 ∓ i (Bondarenko #13, #14, #30). v's terms,
# or nothing.
function _split_trinomial(v::Sym)
    _is_rational_in_x(v) || return nothing
    nu, de = SymJ.numer_denom(v)
    fs = de.kind == SymJ.MUL ? collect(zip(de.args, de.exps)) :
         de.kind == SymJ.POW ? [(de.args[1], de.args[2])] : [(de, SymJ.ONE)]
    c0 = de.kind == SymJ.MUL ? Sym(de.num) : SymJ.ONE
    B, j = nothing, 0
    for (f, e) in fs
        has(f, X) || (c0 *= f^e; continue)
        (B === nothing && _isinteger(e) && _rat(e) > 0) || return nothing
        B, j = f, Int(_rat(e))
    end
    B === nothing && return nothing
    mn = _monomial(nu, X)                                    # numerator k x^m
    mn === nothing && return nothing
    k, m = mn
    (_isinteger(m) && _rat(m) >= 0) || return nothing
    m = Int(_rat(m))
    cs = _coeffs(B, X)
    (cs === nothing || any(c -> has(c, X), cs)) && return nothing
    N = length(cs) - 1
    (iseven(N) && N >= 4) || return nothing
    n = N ÷ 2
    all(i -> i in (0, n, N) || iszero(cs[i+1]), 0:N) || return nothing
    a, b, c = cs[1], cs[n+1], cs[N+1]
    (iszero(a) || iszero(b)) && return nothing               # a binomial: _split_roots
    disc = expand(b^2 - 4a * c)
    iszero(disc) && return nothing
    (m < 2n && !(m == n && j == 1)) || return nothing
    ρ = _ROOTSYMS[1]
    w = try apart(X^m / ((b - ρ + 2c * X^n)^j * (b + ρ + 2c * X^n)^j), X) catch; return nothing end
    w.kind == SymJ.ADD || return nothing
    q = FUNCS["Rt"](disc, 2)
    s = k * (4c)^j / c0
    sum(s * subs(t, ρ => q) for t in _terms(w); init = SymJ.ZERO)
end
# RUBI's ExpandIntegrand[u_.*v_^p_, x] (p not an integer: ExpandIntegrand[v^p, u, x],
# each term of u's expansion times v^p), when u's expansion is _split_trinomial's:
# sqrt(x^2 + x - 1) x/(x^4 - 2x^2 + 2) is a sum over x^2 - 1 ∓ i (Bondarenko #14). u
# with the factors other than the non-integer powers so split, else nothing.
function _expand_algebraic_trinomial(u::Sym)
    u.kind == SymJ.MUL || return nothing
    r, w = Sym(u.num), SymJ.ONE
    for (f, e) in zip(u.args, u.exps)
        if has(f, X) && !_isinteger(e)
            has(e, X) && return nothing
            w *= f^e
        else
            r *= f^e
        end
    end
    (isone(w) || !_is_rational_in_x(r)) && return nothing
    v = _split_trinomial(r)
    v === nothing && return nothing
    sum(t * w for t in _terms(v); init = SymJ.ZERO)
end

# ExpandTrig[u, x], ExpandTrig[u, v, x]: RUBI's is ExpandIntegrand with the trig function
# as the variable, so sin^m/(a + b sin + c sin^2) is split over the roots of the quadratic;
# else, as before, expanded
const _KERNEL = SymJ.Sym(:κ)
function _trig_kernels!(out, u)
    u isa Sym || return out
    if u.kind == SymJ.FN && u.name in _TRIG && has(u, X)
        push!(out, u)
    else
        foreach(a -> _trig_kernels!(out, a), u.args)
        foreach(a -> _trig_kernels!(out, a), u.exps)
    end
    out
end
function _expand_trig(w::Sym)
    ks = unique(_trig_kernels!(Sym[], w))
    if length(ks) == 1
        wk = subs(w, only(ks) => _KERNEL)
        if !has(wk, X)
            wx = subs(wk, _KERNEL => X)
            v = _split_roots(wx)
            v === nothing || return subs(v, X => only(ks))
            # else partial fractions, as RUBI's SmartApart: sin^2/(b + a sin)^2 is 1/a^2 -
            # 2b/(a^2 (b + a sin)) + b^2/(a^2 (b + a sin)^2); expanded, the denominator is
            # multiplied out and no rule takes it (4.5.1.3 #241-#248)
            if _is_rational_in_x(wx) && has(SymJ.numer_denom(wx)[2], X)
                v = try apart(wx, X) catch; wx end
                v.kind == SymJ.ADD && return subs(v, X => only(ks))
            end
        end
    end
    expand(w)
end

function _expand_rational_factors(u::Sym)
    u.kind == SymJ.MUL || return nothing
    r, w = SymJ.ONE, SymJ.ONE
    for (a, k) in zip(u.args, u.exps)
        f = a^k
        _is_rational_in_x(f) ? (r *= f) : (w *= f)
    end
    r *= Sym(u.num)
    (has(r, X) && has(w, X)) || return nothing
    v = try apart(r, X) catch; return nothing end
    v.kind == SymJ.ADD || return nothing
    sum(t * w for t in _terms(v); init = SymJ.ZERO)
end
FUNCS["ExpandToSum"] = (as...) -> expand(length(as) == 3 ? _s(as[1]) * _s(as[2]) : _s(as[1]))
# ExpandTrig[u, v, x]: v expanded alone and u times each term, as RUBI's; when v gives no
# sum, their product expanded
FUNCS["ExpandTrig"] = function (as...)
    length(as) == 3 || return _expand_trig(_s(as[1]))
    u, v = _s(as[1]), _s(as[2])
    w = _expand_trig(v)
    w.kind == SymJ.ADD ? sum(u * t for t in _terms(w); init = SymJ.ZERO) : _expand_trig(u * v)
end

function _is_rational_in_x(e::Sym)
    k = e.kind
    k in (SymJ.NUMBER, SymJ.SYMBOL, SymJ.CONSTANT, SymJ.PARAMETER) && return true
    k == SymJ.ADD && return all(_is_rational_in_x, e.args)
    # a factor's exponent: an integer when its base has x, free of x otherwise (SymJ keeps
    # exp(z) in a product as the base E to the power z: e^(2 i f x) is not rational in x)
    k == SymJ.MUL && return all(_is_rational_in_x, e.args) &&
        all(i -> has(e.args[i], X) ? _isinteger(e.exps[i]) : !has(e.exps[i], X), eachindex(e.args))
    k == SymJ.POW && return _is_rational_in_x(e.args[1]) && (!has(e.args[1], X) ? !has(e.args[2], X) : _isinteger(e.args[2]))
    !has(e, X)
end

# RemoveContent[u, x]: u without its factors free of x (in RUBI, for the argument of a
# log, where a constant factor only changes the constant of integration). RUBI also changes
# the sign of a sum whose first term is negative; here only when a polynomial's lowest and
# highest coefficients both are: -x^2 + sqrt(2) x - 1 (1.1.3.1 #53's, by 1.2.2.3 #64) is
# negative at every real x, and its log complex. log(x - 1) is left as it is.
FUNCS["RemoveContent"] = function (u, x)
    u = _s(u)
    u.kind == SymJ.ADD && return _negative_ends(u) ? expand(-u) : u
    u.kind == SymJ.MUL || return u
    prod((a^e for (a, e) in zip(u.args, u.exps) if has(a, X) || has(e, X)); init = SymJ.ONE)
end
function _negative_ends(u::Sym)
    cs = _coeffs(u, X)
    (cs === nothing || any(c -> has(c, X), cs)) && return false
    i = findfirst(!iszero, cs)
    neg = FUNCS["NegQ"]
    i !== nothing && i < length(cs) && neg(cs[i]) && neg(cs[end])
end

# roots and the parts of numbers
FUNCS["Rt"] = (u, n) -> _s(u)^(1 / _s(n))
# IntPart and FracPart: of a rational, its integer and fractional parts (toward zero, as
# Mathematica's IntegerPart); of a sum, term by term; of anything else, 0 and itself.
# IntPart[u] + FracPart[u] == u always, which is all the rules need for correctness.
function _intpart(u)
    u = _s(u)
    _isrational(u) && return Sym(trunc(Int, _rat(u)))
    u.kind == SymJ.ADD && return sum(_intpart(Sym(c) * a) for (a, c) in zip(u.args, u.coefs); init = _intpart(Sym(u.num)))
    SymJ.ZERO
end
@osrfunc IntPart(u) = _intpart(u)
@osrfunc FracPart(u) = _s(u) - _intpart(u)
@osrfunc IntegerPart(u) = _intpart(u)
@osrfunc FractionalPart(u) = _s(u) - _intpart(u)
@osrfunc Floor(u) = _isrational(u) ? Sym(floor(Int, _rat(u))) : throw(OSRError("Floor"))
@osrfunc Ceiling(u) = _isrational(u) ? Sym(ceil(Int, _rat(u))) : throw(OSRError("Ceiling"))
@osrfunc Mod(a, b) = (_isrational(a) && _isrational(b)) ? Sym(mod(_rat(a), _rat(b))) : throw(OSRError("Mod"))
@osrfunc Re(u) = real(_s(u))
@osrfunc Im(u) = imag(_s(u))
FUNCS["Max"] = (us...) -> (vs = map(_realval, us); any(isnothing, vs) ? throw(OSRError("Max")) : us[argmax(vs)])
FUNCS["Min"] = (us...) -> (vs = map(_realval, us); any(isnothing, vs) ? throw(OSRError("Min")) : us[argmin(vs)])
@osrfunc D(u, x) = diff(_s(u), _s(x))

# ---- lists, replacement and small utilities used by RUBI's With and Module rules

# ReplaceAll[u, x -> v] and ReplaceAll[u, {a -> b, …}]: substitution
FUNCS["ReplaceAll"] = (u, r) -> subs(_s(u), (r isa Pair ? (r,) : Tuple(r))...)
# Part[list, i] (lists from With's values; 1-based)
FUNCS["Part"] = function (l, i)
    (l isa AbstractVector && _isinteger(i)) || throw(OSRError("Part: not a list and an integer"))
    l[Int(_rat(i))]
end
# MemberQ[list, u]: u is in the list; a function name and a head slot's function are
# compared by name (MemberQ[{sin, cos, …}, trig])
FUNCS["MemberQ"] = function (l, u)
    l isa AbstractVector || return false
    n = _fname(u)
    any(a -> isequal(a, u) || (n !== nothing && _fname(a) === n), l)
end
FUNCS["NonsumQ"] = u -> !FUNCS["SumQ"](u)
# GCD of exact rationals
FUNCS["GCD"] = function (us...)
    all(_isrational, us) || throw(OSRError("GCD of numbers that are not rational"))
    Sym(reduce(gcd, map(_rat, us)))
end
# Numer, Denom: RUBI's numerator and denominator (its versions also split numbers)
FUNCS["Numer"] = FUNCS["Numerator"]
FUNCS["Denom"] = FUNCS["Denominator"]

# EasyDQ[u, x]: u is easy to differentiate (RUBI's test before DerivativeDivides tries
# u as the y of u' y^m; without it the 9.3 rules differentiate and simplify every way of
# splitting a product). Its RationalFunctionExponents case is left out.
function _easyd(u, x)
    u isa Sym || return true
    (u.kind in (SymJ.SYMBOL, SymJ.NUMBER) || _free(u, x)) && return true
    FUNCS["BinomialQ"](u, x) && return true
    if u.kind == SymJ.MUL
        # (EasyDQ[u_.*x_^m_., x] is EasyDQ[u, x]: a power of x aside)
        nf = filter(f -> !_free(f, x) && !_xpower(f, x), _factors(u))
        isempty(nf) && return true
        length(nf) == 1 && return _easyd(only(nf), x)
        # a product of powers of linears
        return all(f -> (f.kind == SymJ.POW ? FUNCS["LinearQ"](f.args[1], x) && _free(f.args[2], x) : FUNCS["LinearQ"](f, x)), nf)
    elseif u.kind == SymJ.ADD
        return all(t -> _easyd(t, x), _terms(u))
    elseif u.kind == SymJ.POW
        b, e = u.args
        _free(b, x) && return _easyd(e, x)
        _free(e, x) && return _easyd(b, x)
        return false
    elseif u.kind == SymJ.FN
        length(u.args) == 1 && return _easyd(u.args[1], x)
        length(u.args) == 2 || return false
        _free(u.args[1], x) && return _easyd(u.args[2], x)
        _free(u.args[2], x) && return _easyd(u.args[1], x)
    end
    false
end
_xpower(f, x) = isequal(f, x) || (f.kind == SymJ.POW && isequal(f.args[1], x) && _free(f.args[2], x))
FUNCS["EasyDQ"] = (u, x) -> _easyd(_s(u), _s(x))

# q is (numerically) not free of x: its values at two points differ. A quick test before
# cancel, which is slow on trig and algebraic expressions; inconclusive (false) when a
# value can't be computed
function _numerically_nonfree(q::Sym, x::Sym)
    v1, v2 = _value_at(q, x, 0.43 + 0.29im), _value_at(q, x, 0.71 - 0.13im)
    (v1 === nothing || v2 === nothing) && return false
    abs(v1 - v2) > 1e-6 * (1 + abs(v1))
end
# q's values at the two points agree, small ones too (1e-27 and 1e-14 do not): worth a
# simplify, which is slow, to show it is free of x
function _numerically_constant(q::Sym, x::Sym)
    v1, v2 = _value_at(q, x, 0.43 + 0.29im), _value_at(q, x, 0.71 - 0.13im)
    v1 !== nothing && v2 !== nothing && abs(v1 - v2) <= 1e-6 * max(abs(v1), abs(v2))
end

# DerivativeDivides[y, u, x]: u/D[y, x] when it is free of x, else False; False when y
# is a multiple of x, is not easy to differentiate (EasyDQ), or is a polynomial and u is
# not one of degree one less. RUBI's test is Simplify[u/D[y, x]]: cancel does it for most,
# and simplify, which knows sin, cos and tan of x to be related (csc(x) sec(x) over the
# derivative of log(tan(x)) is 1), for a quotient whose values are the same.
FUNCS["DerivativeDivides"] = function (y, u, x)
    y, u, x = _s(y), _s(u), _s(x)
    _free(cancel(y / x), x) && return false
    if FUNCS["PolynomialQ"](y, x)
        (FUNCS["PolynomialQ"](u, x) && isequal(FUNCS["Expon"](u, x), FUNCS["Expon"](y, x) - 1)) || return false
    else
        _easyd(y, x) || return false
    end
    v = diff(y, x)
    iszero(v) && return false
    q = u / v
    _numerically_nonfree(q, x) && return false
    c = cancel(q)
    _free(c, x) && return c
    _numerically_constant(q, x) || return false
    c = simplify(q)
    _free(c, x) ? c : false
end

# FunctionOfLog[u, x]: {f(x), a x^n, n} when u is f(log(a x^n)) (every log in u of the one
# a x^n, x nowhere else), else False. 3.5 #44 then substitutes x -> log(a x^n):
# Int[log(d + e log(x))/x] (by parts in 3.1.5 #51, for 3.1.5 #173).
struct _NotLog <: Exception end
function _function_of_log(u::Sym)
    T = Sym(:𝓁)
    v = Ref{Any}(nothing)
    function rec(e)
        (e isa Sym && has(e, X)) || return e
        isequal(e, X) && throw(_NotLog())
        if e.kind == SymJ.FN
            e.name in (:Int, :D) && throw(_NotLog())
            if e.name === :log && length(e.args) == 1
                a = e.args[1]
                m = FUNCS["NonfreeFactors"](a, X)
                if isequal(m, X) || (m.kind == SymJ.POW && isequal(m.args[1], X) && !has(m.args[2], X))
                    v[] === nothing ? (v[] = a) : (isequal(v[], a) || throw(_NotLog()))
                    return T
                end
            end
        end
        isempty(e.args) && throw(_NotLog())
        SymJ._rw_parts(rec, e)
    end
    f = try rec(u) catch err; err isa _NotLog ? (return false) : rethrow() end
    v[] === nothing && return false
    m = FUNCS["NonfreeFactors"](v[], X)
    Any[subs(f, T => X), v[], isequal(m, X) ? SymJ.ONE : m.args[2]]
end
FUNCS["FunctionOfLog"] = (u, x) -> _function_of_log(_s(u))
# HasLogQ[u, x]: u has a log of something in x (ours: 3.5 #44's quick test)
_has_log(u) = u isa Sym && ((u.kind == SymJ.FN && u.name === :log && has(u, X)) || any(_has_log, u.args) || any(_has_log, u.exps))
FUNCS["HasLogQ"] = (u, x) -> _has_log(_s(u))

# RUBI's ExpandIntegrand[u (a + b F^v)^m (c + d F^v)^n, x], m and n integers, n < 0:
# partial fractions in y = F^v of the factors linear in y, each term times the rest of u.
# Here every power of F with x in its exponent is to be F^(k v), k an integer (so u is a
# rational function of y times factors without one), and the denominator's factors with
# y linear in y: x^2 F^v/((a + b F^v)(a + 1 + b F^v)) is (a + 1) x^2/(b (a + 1 + b F^v))
# - a x^2/(b (a + b F^v)) (from the arccoth/arccot of a + b F^v by parts, 5.4.1 #225,
# 7.4.1 #291, #292). Nothing otherwise.
function _expand_exp_linear(u::Sym)
    pows = Sym[]
    _x_exponent_powers!(pows, u)
    isempty(pows) && return nothing
    F, v = pows[1].args
    y = Sym(:𝓎)
    w = u
    for p in unique(pows)
        k = expand(p.args[2] / v)
        (isequal(p.args[1], F) && _isinteger(k)) || return nothing
        w = subs(w, p => y^k)
    end
    has(subs(w, y => Sym(:𝓏)), X) || return nothing   # x also outside the powers of F
    w = SymJ.together(w)
    _, d = SymJ.numer_denom(w)
    has(d, y) || return nothing
    for (f, _) in _factor_list(SymJ.factor(d))
        has(f, y) && !(FUNCS["PolyQ"](f, y) && FUNCS["Exponent"](f, y) == 1) && return nothing
    end
    r = try SymJ.apart(w, y) catch; return nothing end
    r.kind == SymJ.ADD || return nothing
    subs(r, y => F^v)
end
# the powers F^e of u with F free of x and x in e
function _x_exponent_powers!(out, u::Sym)
    if u.kind == SymJ.POW && _free(u.args[1], X) && has(u.args[2], X)
        push!(out, u)
    elseif u.kind == SymJ.MUL
        for (b, k) in zip(u.args, u.exps)
            _free(b, X) && has(k, X) && push!(out, b^k)
        end
    end
    foreach(a -> _x_exponent_powers!(out, a), u.args)
    out
end
# the factors of a product with their exponents
_factor_list(e::Sym) = e.kind == SymJ.MUL ? collect(zip(e.args, e.exps)) :
    e.kind == SymJ.POW ? [(e.args[1], e.args[2])] : [(e, SymJ.ONE)]
