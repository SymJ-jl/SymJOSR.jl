# RUBI's predicates and utilities, for any kernel: what rule file 1.1.1.1 uses, and the
# simple ones like them.

# ---- arithmetic and functions

@osrfunc Add(K, as...) = add(K, collect(as))
@osrfunc Multiply(K, as...) = mul(K, collect(as))
@osrfunc Power(K, a, b) = pow(K, a, b)
@osrfunc Rational(K, a, b) = mul(K, [a, inv_(K, b)])
@osrfunc Sqrt(K, a) = pow(K, a, number(K, 1 // 2))
@osrfunc Exp(K, a) = pow(K, constant(K, :E), a)
@osrfunc List(K, as...) = Any[as...]

# OSR's function heads => Julia's names
const FUNCTION_NAMES = Dict{String,Symbol}("Log" => :log,
    ("$(uppercasefirst(string(f)))" => f for f in (:sin, :cos, :tan, :cot, :sec, :csc, :sinh, :cosh, :tanh, :coth, :sech, :csch))...,
    ("$f" => f for f in (:sin, :cos, :tan, :cot, :sec, :csc))...,
    ("A$(f)" => Symbol(:a, f) for f in (:sin, :cos, :tan, :cot, :sec, :csc, :sinh, :cosh, :tanh, :coth, :sech, :csch))...)
for (h, f) in FUNCTION_NAMES
    FUNCS[h] = (K, as...) -> fncall(K, f, collect(as))
end

# ---- structure and value

_all(f, u::AbstractVector) = all(f, u)
_all(f, u) = f(u)
isfree(u, x) = !has(u, x)

@osrfunc FreeQ(K, u, x) = _all(t -> isfree(t, x), u)
@osrfunc EqQ(K, u, v) = isequalvalue(K, u, v)
@osrfunc NeQ(K, u, v) = !isequalvalue(K, u, v)
@osrfunc IntegerQ(K, u) = isintnum(u)
@osrfunc IntegersQ(K, us...) = all(isintnum, us)
@osrfunc RationalQ(K, us...) = all(isexactnum, us)
@osrfunc FractionQ(K, us...) = all(u -> isexactnum(u) && !isintnum(u), us)
@osrfunc IGtQ(K, u, n) = isintnum(u) && numval(u) > numval(n)
@osrfunc ILtQ(K, u, n) = isintnum(u) && numval(u) < numval(n)
# (as RUBI's GtQ, false when one is not a real constant)
function _ordered(K, op, us)
    vs = map(u -> realvalue(K, u), us)
    !any(isnothing, vs) && all(i -> op(vs[i], vs[i+1]), 1:length(vs)-1)
end
@osrfunc GtQ(K, us...) = _ordered(K, >, us)
@osrfunc LtQ(K, us...) = _ordered(K, <, us)
@osrfunc GeQ(K, us...) = _ordered(K, >=, us)
@osrfunc LeQ(K, us...) = _ordered(K, <=, us)
@osrfunc Not(K, b) = b !== true
SPECIAL["And"] = (as, c) -> all(a -> ev(a, c) === true, as)
SPECIAL["Or"] = (as, c) -> any(a -> ev(a, c) === true, as)
SPECIAL["If"] = (as, c) -> ev(as[1], c) === true ? ev(as[2], c) : ev(as[3], c)

# ---- polynomials

function linearq(K, u, x)
    cs = polycoeffs(K, u, x)
    cs !== nothing && length(cs) == 2 && all(c -> isfree(c, x), cs)
end
@osrfunc LinearQ(K, u, x) = _all(v -> linearq(K, v, x), u)
function coefficient(K, u, x, n = one_(K))
    cs = polycoeffs(K, u, x)
    cs === nothing && throw(OSRError("Coefficient: not a polynomial"))
    k = Int(numval(n))
    0 <= k < length(cs) ? cs[k+1] : zero_(K)
end
FUNCS["Coefficient"] = coefficient

# ---- parts, substitution

free_factors(K, u, x) = mul(K, [f for f in factors(K, u) if isfree(f, x)])
nonfree_factors(K, u, x) = mul(K, [f for f in factors(K, u) if !isfree(f, x)])
@osrfunc FreeFactors(K, u, x) = free_factors(K, u, x)
@osrfunc NonfreeFactors(K, u, x) = nonfree_factors(K, u, x)
# (of a sum, RUBI also takes out a common factor and a sign: not done here. The answer
# differs by a constant.)
@osrfunc RemoveContent(K, u, x) = isprod(u) ? nonfree_factors(K, u, x) : u
@osrfunc Subst(K, u, x, v) = subst(K, u, x, v)

SPECIAL["Int"] = function (as, c::Ctx)
    isequal(ev(as[2], c), intvar(c.K)) ||        # (== can build an equation)
        throw(OSRError("Int in a variable other than x"))
    _integral(c, expr(c.K, ev(as[1], c)))
end
