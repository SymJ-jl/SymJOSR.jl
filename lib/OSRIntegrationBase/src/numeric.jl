# Values at a point, through the kernel's accessors: the test for zero, and the check of an
# antiderivative.

const NUMERIC = Dict{Symbol,Function}(f => getfield(Base, f) for f in
    (:log, :sin, :cos, :tan, :cot, :sec, :csc, :sinh, :cosh, :tanh, :coth, :sech, :csch,
     :asin, :acos, :atan, :acot, :asec, :acsc, :asinh, :acosh, :atanh, :acoth, :asech, :acsch, :sqrt, :exp, :abs))
# 2F1(a, b; c; z) by its series near 0 and then, along the ray to z, by Taylor series of its
# differential equation: z (1 - z) f'' + (c - (a + b + 1) z) f' - a b f = 0
function _hyp2f1(a, b, c, z)
    T = typeof(z)
    iszero(z) && return one(T)
    eps_ = abs(eps(real(T)))
    function step(z0, f0, f1, h)         # f and f' at z0 + h
        t0, t1 = f0, f1 * h
        s, ds = t0 + t1, t1
        p, q, r = z0 * (1 - z0), 1 - 2z0, a + b + 1
        for n in 0:20_000                # t_n = f_n h^n
            t2 = -(((n + 1) * (n * q + c - r * z0)) * t1 * h - (n * (n - 1) + r * n + a * b) * t0 * h^2) / ((n + 1) * (n + 2) * p)
            s += t2; ds += (n + 2) * t2
            abs(t2) * (n + 2) < eps_ * abs(s) && abs(t1) * (n + 2) < eps_ * abs(s) && return (s, ds / h)
            t0, t1 = t1, t2
        end
        throw(DomainError(z, "2F1"))
    end
    z0 = abs(z) <= 1 // 2 ? z : z / (2abs(z))
    t = one(T); s = t; ds = zero(T)      # the series at 0
    for n in 0:20_000
        t *= (a + n) * (b + n) / ((c + n) * (n + 1)) * z0
        s += t; ds += (n + 1) * t
        abs(t) * (n + 1) < eps_ * abs(s) && break
    end
    ds /= z0
    while abs(z - z0) > eps_
        h = min(abs(z0), abs(1 - z0)) / 2
        h = abs(z - z0) <= h ? z - z0 : (z - z0) / abs(z - z0) * h
        s, ds = step(z0, s, ds, h)
        z0 += h
    end
    s
end
NUMERIC[:_₂F₁] = _hyp2f1
const NUMERIC_NAMES = Dict{Symbol,Any}(:π => π, :ℯ => ℯ, :im => im)

function leaves!(out, K, u)
    if issum(u)
        foreach(t -> leaves!(out, K, t), terms(K, u))
    elseif isprod(u)
        foreach(((b, e),) -> (leaves!(out, K, b); leaves!(out, K, e)), factorpairs(u))
    elseif ispow(u)
        foreach(a -> leaves!(out, K, a), base_exp(K, u))
    elseif isfn(u)
        foreach(a -> leaves!(out, K, a), fnargs(u))
    elseif !isnum(u)
        haskey(NUMERIC_NAMES, symname(u)) || push!(out, symname(u))
    end
    out
end

"the value of u, each leaf's from env (name => value), in Complex{T}"
function value(K, u, env, ::Type{T}) where {T}
    v(w) = value(K, w, env, T)::Complex{T}
    isnum(u) && return Complex{T}(numval(u))
    issum(u) && return sum(v, terms(K, u))
    isprod(u) && return Complex{T}(coef(u)) * prod(_pow(v(b), e, v) for (b, e) in factorpairs(u); init = one(Complex{T}))
    ispow(u) && return ((b, e) = base_exp(K, u); _pow(v(b), e, v))
    isfn(u) && return Complex{T}(NUMERIC[fnname(u)](map(v, fnargs(u))...))
    n = symname(u)
    Complex{T}(haskey(env, n) ? env[n] : NUMERIC_NAMES[n])
end
_pow(b, e, v) = isintnum(e) && abs(numval(e)) < 10^4 ? b^Int(numval(e)) : b^v(e)

# generic complex rational points, the same for each call: the first with positive real
# parts, the second with negative ones, where sqrt(x^2) is not x
_point(names, j) = Dict{Symbol,Complex{Rational{BigInt}}}(n =>
    ((isodd(j) ? 1 : -1) * (31 + 7k + 13j) // big(100) + (17 + 5k + 11j) // big(100) * im) for (k, n) in enumerate(sort!(collect(names))))

# u is zero, as Mathematica's PossibleZeroQ: by its value at a generic point, in Float64
# when that is clearly not 0, and otherwise to 256 bits at two points.
function isazero(K, u)
    isnum(u) && return iszero(numval(u))
    names = leaves!(Set{Symbol}(), K, u)
    try
        p = _point(names, 1)
        v = value(K, u, p, Float64)
        s = issum(u) ? sum(t -> abs(value(K, t, p, Float64)), terms(K, u)) : 1.0
        isfinite(v) && isfinite(s) && abs(v) > 1e-6 * (1 + s) && return false
        setprecision(BigFloat, 256) do
            all(j -> (w = value(K, u, _point(names, j), BigFloat); isfinite(w) && abs(w) < big(10.0)^-40), 1:2)
        end
    catch err
        err isa InterruptException && rethrow()
        false
    end
end
isequalvalue(K, u, v) = isequal(u, v) || isazero(K, sub(K, u, v))

# ---- the derivative at a point

# u and du/dx, exactly by the rules of differentiation. A function whose value is not computed
# (elliptic, Appell) has an arbitrary one: right when, as in the rules' answers, what multiplies
# it is constant or its value cancels, and otherwise the check fails.
const DERIVATIVE = Dict{Symbol,Function}(
    :log => z -> 1 / z, :exp => exp, :sqrt => z -> 1 / 2sqrt(z), :sin => cos, :cos => z -> -sin(z),
    :tan => z -> sec(z)^2, :cot => z -> -csc(z)^2, :sec => z -> sec(z) * tan(z), :csc => z -> -csc(z) * cot(z),
    :sinh => cosh, :cosh => sinh, :tanh => z -> sech(z)^2, :coth => z -> -csch(z)^2,
    :sech => z -> -sech(z) * tanh(z), :csch => z -> -csch(z) * coth(z),
    :asin => z -> 1 / sqrt(1 - z^2), :acos => z -> -1 / sqrt(1 - z^2), :atan => z -> 1 / (1 + z^2), :acot => z -> -1 / (1 + z^2),
    :asec => z -> 1 / (z^2 * sqrt(1 - 1 / z^2)), :acsc => z -> -1 / (z^2 * sqrt(1 - 1 / z^2)),
    :asinh => z -> 1 / sqrt(z^2 + 1), :acosh => z -> 1 / (sqrt(z - 1) * sqrt(z + 1)), :atanh => z -> 1 / (1 - z^2),
    :acoth => z -> 1 / (1 - z^2), :asech => z -> -1 / (z * (z + 1) * sqrt((1 - z) / (1 + z))), :acsch => z -> -1 / (z^2 * sqrt(1 + 1 / z^2)))
const ARBITRARY = 0.7316 + 0.4127im

function dvalue(K, u, env, x::Symbol, ::Type{T}) where {T}
    d(w) = dvalue(K, w, env, x, T)::Tuple{Complex{T},Complex{T}}
    o = zero(Complex{T})
    isnum(u) && return Complex{T}(numval(u)), o
    issum(u) && return reduce((p, q) -> p .+ q, map(d, terms(K, u)))
    if isprod(u) || ispow(u)
        v, dv = isprod(u) ? Complex{T}(coef(u)) : one(Complex{T}), o
        for (b, e) in (isprod(u) ? factorpairs(u) : (base_exp(K, u),))
            (bv, db), (n, dn) = d(b), d(e)
            p = isintnum(e) && abs(numval(e)) < 10^4 ? bv^Int(numval(e)) : bv^n
            dp = iszero(db) ? o : n * p / bv * db
            iszero(dn) || (dp += p * log(bv) * dn)
            v, dv = v * p, dv * p + v * dp
        end
        return v, dv
    end
    if isfn(u)
        f, as = fnname(u), map(d, fnargs(u))
        a, da = first.(as), last.(as)
        all(iszero, da) && return haskey(NUMERIC, f) ? Complex{T}(NUMERIC[f](a...)) : Complex{T}(ARBITRARY), o
        haskey(DERIVATIVE, f) && return Complex{T}(NUMERIC[f](a[1])), DERIVATIVE[f](a[1]) * da[1]
        still(i) = iszero(da[i]) || abs(da[i]) < sqrt(eps(T)) || throw(DomainError(f, "a parameter depends on x"))
        if f === :_₂F₁
            foreach(still, 1:3)
            p, q, r, z = a
            return _hyp2f1(p, q, r, z), p * q / r * _hyp2f1(p + 1, q + 1, r + 1, z) * da[4]
        elseif f in (:EllipticF, :EllipticE, :EllipticPi)
            i = f === :EllipticPi ? 2 : 1
            foreach(still, filter(!=(i), eachindex(a)))
            w = sqrt(1 - a[end] * sin(a[i])^2)
            return Complex{T}(ARBITRARY), (f === :EllipticE ? w : f === :EllipticF ? 1 / w : 1 / ((1 - a[1] * sin(a[2])^2) * w)) * da[i]
        elseif f === :appellf1
            # y^a F(a; b, c; a + 1; s y, t y) has the derivative a y^(a - 1) (1 - s y)^-b (1 - t y)^-c
            foreach(still, 1:4)
            p, b, c, r, y, z = a
            abs(r - p - 1) < sqrt(eps(T)) && abs(da[5] / y - da[6] / z) < sqrt(eps(T)) || throw(DomainError(f, "this form"))
            F = Complex{T}(ARBITRARY)
            return F, p * ((1 - y)^-b * (1 - z)^-c - F) * da[5] / y
        end
        throw(KeyError(f))
    end
    n = symname(u)
    n === x ? (Complex{T}(env[n]), one(Complex{T})) : (Complex{T}(haskey(env, n) ? env[n] : NUMERIC_NAMES[n]), o)
end

"""
    verify(K, F, u, x; Ku = K) -> Bool

Whether dF/dx = u at two generic points, one with positive and one with negative real parts,
to ~30 digits. `u` may be an expression of another kernel, `Ku`.
"""
function verify(K, F, u, x; Ku = K)
    n = symname(x)
    names = union!(leaves!(Set{Symbol}(), K, F), leaves!(Set{Symbol}(), Ku, u), [n])
    setprecision(BigFloat, 256) do
        all(1:2) do j
            p = _point(names, j)
            d, w = dvalue(K, F, p, n, BigFloat)[2], value(Ku, u, p, BigFloat)
            abs(d - w) < big(10.0)^-30 * (1 + abs(w))
        end
    end
end
