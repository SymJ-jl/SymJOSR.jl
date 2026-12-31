# SimplerIntegrandQ[u, v, x] (IntegrationUtilityFunctions.m, RUBI 4.16.1), for 9.3's
# Int[u, x] := With[{v = SimplifyIntegrand[u, x]}, Int[v, x] /; SimplerIntegrandQ[v, u, x]]:
# u is simpler than v as an integrand. With their common factors cancelled, u's leaf
# count is under 6/10 of v's, or u is a rational function of x and v is not, or both are
# and the degrees of u's numerator and denominator add up to less than v's.

# CancelCommonFactors[u, v]: the factors u and v share removed from both (once each)
function _cancel_common_factors(u::Sym, v::Sym)
    us, vs = _factors(u), _factors(v)
    rest = Sym[]
    for f in us
        i = findfirst(g -> isequal(g, f), vs)
        i === nothing ? push!(rest, f) : deleteat!(vs, i)
    end
    prod(rest; init = SymJ.ONE), prod(vs; init = SymJ.ONE)
end

# RationalFunctionExponents[u, x]: (the degree of u's numerator, of its denominator)
function _rational_function_exponents(u::Sym, x::Sym)
    FUNCS["PolynomialQ"](u, x) && return (Int(_rat(FUNCS["Expon"](u, x))), 0)
    if ispow(u) && _isinteger(powexp(u))
        k = Int(_rat(powexp(u)))
        n, d = _rational_function_exponents(powbase(u), x)
        return k > 0 ? (k * n, k * d) : (-k * d, -k * n)
    end
    if isprod(u)
        n, d = 0, 0
        for f in _factors(u)
            a, b = _rational_function_exponents(f, x)
            n += a; d += b
        end
        return (n, d)
    end
    if issum(u)
        v = cancel(u)
        issum(v) || return _rational_function_exponents(v, x)
        ts = _terms(u)
        n, d = _rational_function_exponents(ts[1], x)
        for t in ts[2:end]
            a, b = _rational_function_exponents(t, x)
            n, d = max(n + b, a + d), d + b
        end
        return (n, d)
    end
    (0, 0)
end

function _simpler_integrand(u::Sym, v::Sym, x::Sym)
    u1, v1 = _cancel_common_factors(u, v)
    leafcount(u1) < 6 // 10 * leafcount(v1) && return true
    FUNCS["RationalFunctionQ"](u1, x) || return false
    FUNCS["RationalFunctionQ"](v1, x) || return true
    sum(_rational_function_exponents(u1, x)) < sum(_rational_function_exponents(v1, x))
end
FUNCS["SimplerIntegrandQ"] = (u, v, x) -> _simpler_integrand(_s(u), _s(v), _s(x))
