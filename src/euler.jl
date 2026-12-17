# The Euler substitutions (IntegrationUtilityFunctions.m, RUBI 4.16.1), for 9.3's
#   Int[u, x] := With[{lst = FunctionOfSquareRootOfQuadratic[u, x]},
#     2 Subst[Int[lst[[1]], x], x, lst[[2]]] /; Not[FalseQ[lst]] && EqQ[lst[[3]], k]] /;
#     EulerIntegrandQ[u, x]
# for k = 1, 2, 3: u a rational function of x and sqrt(a + b x + c x^2) is integrated as a
# rational function of t, with t = sqrt(c) x + sqrt(q) (c > 0), (sqrt(q) - sqrt(a))/x
# (a > 0), or 2 c sqrt(q)/(b - sqrt(b^2 - 4 a c) + 2 c x) (otherwise). Mathematica's
# Simplify of the new integrand is cancel here (simplify is not interruptible).

_half_integer(n::Sym) = _isrational(n) && !_isinteger(n) && _isinteger(2n)
_quadratic(u::Sym, x::Sym) = FUNCS["QuadraticQ"](u, x)

# a x + b u^n (a, b free of x, n + 1/2 an integer, u quadratic): (u, n), or nothing
function _ax_bun(s::Sym, x::Sym)
    s.kind == SymJ.ADD || return nothing
    ts = _terms(s)
    length(ts) == 2 || return nothing
    for (t1, t2) in ((ts[1], ts[2]), (ts[2], ts[1]))
        m = _monomial(t1, x)
        (m !== nothing && isone(m[2])) || continue
        w = FUNCS["NonfreeFactors"](t2, x)
        w.kind == SymJ.POW && _half_integer(w.args[2]) && _quadratic(w.args[1], x) || continue
        return (w.args[1], w.args[2])
    end
    nothing
end
# (a x + b u^n)^p's p allows the substitution: not rational, or a negative integer and u
# not a binomial
_euler_p(p::Sym, u::Sym, x::Sym) = !_isrational(p) || (_isinteger(p) && _rat(p) < 0 && !FUNCS["BinomialQ"](u, x))
_base_exp(f::Sym) = f.kind == SymJ.POW ? (f.args[1], f.args[2]) : (f, SymJ.ONE)

# EulerIntegrandQ[u, x]
function _euler_integrand(u::Sym, x::Sym)
    # (a x + b u^n)^p
    if u.kind == SymJ.POW
        un = _ax_bun(u.args[1], x)
        un !== nothing && return _euler_p(u.args[2], un[1], x)
    end
    u.kind == SymJ.MUL && isone(u.num) && length(u.args) == 2 || return false
    fs = _factors(u)
    for (f, g) in ((fs[1], fs[2]), (fs[2], fs[1]))
        # v^m (a x + b u^n)^p, v = u, 2m an integer
        v, m = _base_exp(f)
        if g.kind == SymJ.POW && _isinteger(2m)
            un = _ax_bun(g.args[1], x)
            un !== nothing && isequal(un[1], v) && _euler_p(g.args[2], un[1], x) && return true
        end
        # u^n v^p, p a negative integer, n + 1/2 an integer, u and v quadratic, v not a binomial
        (b1, n), (b2, p) = _base_exp(f), _base_exp(g)
        if _isinteger(p) && _rat(p) < 0 && _half_integer(n) && _quadratic(b1, x) && _quadratic(b2, x) &&
           !FUNCS["BinomialQ"](b2, x)
            return true
        end
    end
    false
end
FUNCS["EulerIntegrandQ"] = (u, x) -> _euler_integrand(_s(u), _s(x))

# a power of a quadratic polynomial with a half-integer exponent
_sqrt_quadratic_power(u::Sym, x::Sym) = u.kind == SymJ.POW && _half_integer(u.args[2]) &&
    FUNCS["PolynomialQ"](u.args[1], x) && _eq(FUNCS["Expon"](u.args[1], x), 2)

# FunctionOfSquareRootOfQuadratic[u, v, x]: [q] when u is a rational function of x and
# sqrt(q) (q quadratic, the same in each power, v if not false); false otherwise
function _fsrq(u::Sym, v, x::Sym)
    (_atomq(u) || !has(u, x)) && return Any[v]
    if u.kind == SymJ.POW && !has(u.args[2], x)
        if _sqrt_quadratic_power(u, x)
            return v === false || isequal(u.args[1], v) ? Any[u.args[1]] : false
        end
        return _fsrq(u.args[1], v, x)
    end
    u.kind in (SymJ.MUL, SymJ.ADD) || return false
    lst = Any[v]
    for p in _parts(u)
        lst = _fsrq(p, lst[1], x)
        lst === false && return false
    end
    lst
end

# SquareRootOfQuadraticSubst[u, vv, xx, x]: the powers sqrt(q)^k as vv^k, x as xx
function _srq_subst(u::Sym, vv::Sym, xx::Sym, x::Sym)
    (_atomq(u) || !has(u, x)) && return isequal(u, x) ? xx : u
    if u.kind == SymJ.POW && !has(u.args[2], x)
        _sqrt_quadratic_power(u, x) && return vv^(2u.args[2])
        return _srq_subst(u.args[1], vv, xx, x)^u.args[2]
    end
    _map_parts(p -> _srq_subst(p, vv, xx, x), u)
end

# FunctionOfSquareRootOfQuadratic[u, x]: [the new integrand, the substitution, the case]
function _function_of_sqrt_quadratic(u::Sym, x::Sym)
    _binomial_power_form(u, x) && return false
    tmp = _fsrq(u, false, x)
    (tmp === false || tmp[1] === false) && return false
    q = tmp[1]
    C(k) = FUNCS["Coefficient"](q, x, Sym(k))
    a, b, c = C(0), C(1), C(2)
    ((_eq(a, 0) && _eq(b, 0)) || _eq(b^2 - 4a * c, 0)) && return false
    vv, xx, J, t, k = _euler_substitution(q, x)
    Any[cancel(_srq_subst(u, vv, xx, x) * J), t, Sym(k)]
end
# sqrt(q) and x in terms of t (written x), dx/dt/2, t in terms of x, and the case
function _euler_substitution(q::Sym, x::Sym)
    C(k) = FUNCS["Coefficient"](q, x, Sym(k))
    a, b, c = C(0), C(1), C(2)
    if FUNCS["PosQ"](c)
        s = FUNCS["Rt"](c, Sym(2))
        n, r = a * s + b * x + s * x^2, b + 2s * x
        return n / r, (x^2 - a) / r, n / r^2, s * x + sqrt(q), 2
    end
    if FUNCS["PosQ"](a)
        s = FUNCS["Rt"](a, Sym(2))
        n, r = c * s - b * x + s * x^2, c - x^2
        return n / r, (2s * x - b) / r, n / r^2, (sqrt(q) - s) / x, 1
    end
    s = FUNCS["Rt"](b^2 - 4a * c, Sym(2))
    r = c - x^2
    -s * x / r, -(b * c + c * s + (s - b) * x^2) / (2c * r), -s * x / r^2, 2c * sqrt(q) / (b - s + 2c * x), 3
end
# MatchQ[u, x^m. (a + b x^n.)^p /; FreeQ[{a, b, m, n, p}, x]]: a binomial power (its own rules)
function _binomial_power_form(u::Sym, x::Sym)
    ps = Sym[]
    for f in _factors(u)
        has(f, x) || continue
        m = _monomial(f, x)
        m !== nothing && isone(m[1]) && continue          # x^m
        push!(ps, f)
    end
    length(ps) == 1 && ps[1].kind == SymJ.POW && !has(ps[1].args[2], x) || return false
    ms = _monomials(ps[1].args[1], x)
    ms !== nothing && length(ms) == 2 && haskey(ms, SymJ.ZERO) && !_eq(ms[SymJ.ZERO], 0)
end
FUNCS["FunctionOfSquareRootOfQuadratic"] = (u, x) -> _function_of_sqrt_quadratic(_s(u), _s(x))

# Not a rule of RUBI's: u rational in x and sqrt(Q), Q quadratic, with C + D sqrt(Q) in its
# denominator (C, D polynomials), when no rule integrates it (1.3.2 #598, #650, #669-#671,
# #725, #858, #882, #883): u is R + T/sqrt(Q), R and T rational, with the conjugate, or one
# of the Euler substitutions. Both give functions with the right derivative which can jump
# where u is regular: the conjugate's C^2 - D^2 Q can have a real zero that C + D sqrt(Q)
# has not (1/(1 + x + sqrt(1 + x^2)) gets log(x) + atanh(sqrt(1 + x^2)), off by πi/2 across 0),
# and the substitution's logarithms are complex when its denominator has complex roots
# (#882). So the conjugate is for when it adds no such zero, as in RUBI's answers.

# (A, B, C, D, N, Q): u = (A + B sqrt(Q))/(C + D sqrt(Q)), N = C^2 - D^2 Q; or nothing
function _mixed_root_parts(u::Sym)
    (u.kind == SymJ.MUL || u.kind == SymJ.POW) && leafcount(u) <= 150 || return nothing
    qs = unique(_sqrt_radicands!(Sym[], u))
    length(qs) == 1 && _quadratic(qs[1], X) || return nothing
    Q, s = qs[1], Sym(:𝓈)
    c0, c1, c2 = _coeffs(Q, X)
    iszero(expand(c1^2 - 4c0 * c2)) && return nothing
    v = subs(u, sqrt(Q) => s)
    isempty(_sqrt_radicands!(Sym[], v)) || return nothing
    n, d = SymJ.numer_denom(cancel(v))
    (has(d, s) && has(d, X) && FUNCS["PolynomialQ"](n, X) && FUNCS["PolynomialQ"](d, X)) || return nothing
    # a polynomial in s as (even part, odd part/s), with s^2 = Q
    function parts(p)
        cs = _coeffs(expand(p), s)
        cs === nothing && return nothing
        part(i0) = expand(sum(Sym[cs[i] * Q^((i - i0) ÷ 2) for i in i0:2:length(cs)]; init = SymJ.ZERO))
        part(1), part(2)
    end
    ab, cd = parts(n), parts(d)
    (ab === nothing || cd === nothing || any(iszero, cd)) && return nothing
    N = expand(cd[1]^2 - cd[2]^2 * Q)
    iszero(N) ? nothing : (ab..., cd..., N, Q)
end
# the roots of a polynomial without multiple roots (coefficients from the lowest degree), by
# the Durand-Kerner iteration; nothing if it doesn't converge
function _poly_roots(cs::Vector{Float64})
    cs = cs ./ cs[end]
    n = length(cs) - 1
    ρ = 1 + maximum(abs, cs[1:n])^(1 / n)
    z = [ρ * (0.4 + 0.9im)^k for k in 0:n-1]
    for _ in 1:500
        δ = 0.0
        for i in 1:n
            h = evalpoly(z[i], cs) / prod(z[i] - z[j] for j in 1:n if j != i; init = 1.0 + 0im)
            isfinite(h) || return nothing
            z[i] -= h
            δ = max(δ, abs(h) / (1 + abs(z[i])))
        end
        δ < 1e-13 && return z
    end
    nothing
end
# every real zero of C^2 - D^2 Q with Q > 0 is one of C + D sqrt(Q); false too if that can't
# be told: with symbols in u, or if the roots aren't found
function _conjugate_is_regular(C::Sym, D::Sym, N::Sym, Q::Sym)
    all(p -> all(s -> isequal(s, X), SymJ.free_symbols(p)), (C, D, Q)) || return false
    val(p, z) = (v = _value_at(p, X, complex(z)); v === nothing ? NaN : real(v))
    for f in _factors(factor(N))
        has(f, X) || continue
        cs = _coeffs(f.kind == SymJ.POW ? f.args[1] : f, X)
        cs === nothing && return false
        fs = Float64[val(c, 0.0) for c in cs]
        all(isfinite, fs) || return false
        zs = _poly_roots(fs)
        zs === nothing && return false
        for z in zs
            abs(imag(z)) < 1e-7 * (1 + abs(z)) || continue
            q = val(Q, real(z))
            q > 1e-9 || continue
            c, d = val(C, real(z)), val(D, real(z)) * sqrt(q)
            abs(c + d) < 1e-5 * (abs(c) + abs(d)) || return false
        end
    end
    true
end
# (v, t): ∫ u dx = ∫ v dt, with v written in x. The powers in a denominator are kept, for
# the rules for (a + b x + c x^2)^p: #598's cube multiplied out is not integrated.
function _euler_rational(u::Sym, Q::Sym)
    vv, xx, J, t, _ = _euler_substitution(Q, X)
    num, den = 2J, SymJ.ONE
    for f in _factors(u)
        b, e = _base_exp(f)
        if b.kind == SymJ.ADD && _isinteger(e) && _rat(e) < -1
            n, d = SymJ.numer_denom(cancel(_srq_subst(b, _s(vv), _s(xx), X)))
            num, den = num * d^(-e), den * n^(-e)
        else
            num *= _srq_subst(f, _s(vv), _s(xx), X)
        end
    end
    _s(cancel(num) / den), _s(t)
end
# the antiderivative, or nothing
function _mixed_root_int(u::Sym, depth::Int)
    p = _mixed_root_parts(u)
    p === nothing && return nothing
    A, B, C, D, N, Q = p
    if _conjugate_is_regular(C, D, N, Q)
        r = _int_or_nothing(_s(cancel(expand(A * C - B * D * Q) / N)), depth)
        r === nothing && return nothing
        w = _int_or_nothing(_s(cancel(expand((B * C - A * D) * Q) / N) / sqrt(Q)), depth)
        return w === nothing ? nothing : _s(r + w)
    end
    v, t = _euler_rational(u, Q)
    w = _int_or_nothing(v, depth)
    w === nothing ? nothing : _s(subs(w, X => t))
end
