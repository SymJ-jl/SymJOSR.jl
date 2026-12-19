# OSR (Mathematica) function heads and the SymJ functions they mean. A name SymJ does not
# know gives an inert function node: the result is right, but SymJ can't evaluate or
# differentiate it, so it can't be checked. src/specialfunctions.jl registers the ones
# RUBI's answers use that SymJ lacks (logint, sinhint, coshint, EllipticF/E/Pi).
# (AppellF1 is SymJ's appellf1, same arguments: a, b1, b2, c, x, y. HypergeometricPFQ is
# still inert.)

const FUNCTION_NAMES = Dict{String,Symbol}(
    # RUBI writes the integrand's trig functions in lower case ("inert" trig functions
    # that Mathematica does not evaluate). SymJ keeps sin, ..., csc as they are written,
    # so they map to the ordinary functions.
    "Sin" => :sin, "Cos" => :cos, "Tan" => :tan, "Cot" => :cot, "Sec" => :sec, "Csc" => :csc,
    "sin" => :sin, "cos" => :cos, "tan" => :tan, "cot" => :cot, "sec" => :sec, "csc" => :csc,
    "Sinh" => :sinh, "Cosh" => :cosh, "Tanh" => :tanh, "Coth" => :coth, "Sech" => :sech, "Csch" => :csch,
    "ArcSin" => :asin, "ArcCos" => :acos, "ArcTan" => :atan, "ArcCot" => :acot, "ArcSec" => :asec, "ArcCsc" => :acsc,
    "Asin" => :asin, "Acos" => :acos, "Atan" => :atan, "Acot" => :acot, "Asec" => :asec, "Acsc" => :acsc,
    "Asinh" => :asinh, "Acosh" => :acosh, "Atanh" => :atanh, "Acoth" => :acoth, "Asech" => :asech, "Acsch" => :acsch,
    "Abs" => :abs, "Sign" => :sign,
    "Erf" => :erf, "Erfc" => :erfc, "Erfi" => :erfi,
    "FresnelS" => :fresnels, "FresnelC" => :fresnelc,
    "ProductLog" => :lambertw, "Gamma" => :gamma, "Factorial" => :factorial, "LogGamma" => :loggamma, "PolyGamma" => :polygamma,
    "ExpIntegralEi" => :expinti, "ExpIntegralE" => :expint, "LogIntegral" => :logint,
    "SinIntegral" => :sinint, "CosIntegral" => :cosint,
    "SinhIntegral" => :sinhint, "CoshIntegral" => :coshint,
    "Zeta" => :zeta, "PolyLog" => :li,
    "Hypergeometric2F1" => :_₂F₁, "Hypergeometric1F1" => :_₁F₁,
    "EllipticF" => :EllipticF, "EllipticE" => :EllipticE, "EllipticPi" => :EllipticPi,
    "BesselJ" => :besselj, "BesselY" => :bessely, "BesselI" => :besseli, "BesselK" => :besselk,
    "AppellF1" => :appellf1, "HypergeometricPFQ" => :HypergeometricPFQ,
)

_symfn(name::Symbol) = (as...) -> apply_function(name, Sym[Sym(a) for a in as])

# heads allowed in patterns: arithmetic is handled by `pat` itself
const PATTERN_HEADS = Dict{String,Any}(
    "Sqrt" => sqrt, "Log" => log, "Exp" => exp,
)
for (k, v) in FUNCTION_NAMES
    PATTERN_HEADS[k] = _symfn(v)
end

# ---- arithmetic and elementary functions for evaluation

_sym(v) = v isa Sym ? v : Sym(v)

FUNCS["Multiply"] = (as...) -> prod(_sym, as; init = SymJ.ONE)
FUNCS["Add"] = (as...) -> sum(_sym, as; init = SymJ.ZERO)
FUNCS["Power"] = (a, b) -> _sym(a)^_sym(b)
FUNCS["Rational"] = (a, b) -> _sym(a) / _sym(b)
FUNCS["Sqrt"] = a -> sqrt(_sym(a))
FUNCS["Exp"] = a -> exp(_sym(a))
FUNCS["Log"] = (as...) -> length(as) == 1 ? log(_sym(as[1])) : log(_sym(as[2])) / log(_sym(as[1]))
FUNCS["List"] = (as...) -> Any[as...]
for (k, v) in FUNCTION_NAMES
    FUNCS[k] = _symfn(v)
end
# PolyLog[n, z] of an integer n <= 1 is elementary, and Mathematica evaluates it: PolyLog[1,
# z] = -Log[1 - z], PolyLog[0, z] = z/(1 - z), PolyLog[n - 1, z] = z D[PolyLog[n, z], z].
# RUBI's rules rely on it: 8.8's integration by parts lowers the order to 1, and the
# rules for logs take over.
const _PLZ = SymJ.Sym(:ζ)
function _polylog(n, z)
    n, z = _sym(n), _sym(z)
    (_isinteger(n) && _rat(n) <= 1 && _rat(n) >= -6) || return apply_function(:li, Sym[n, z])
    k = Int(_rat(n))
    k == 1 && return -log(1 - z)
    w = _PLZ / (1 - _PLZ)
    for _ in 1:-k
        w = cancel(_PLZ * diff(w, _PLZ))
    end
    subs(w, _PLZ => z)
end
FUNCS["PolyLog"] = _polylog
# Gamma[n, z] of a positive integer n is elementary, and Mathematica evaluates it:
# (n - 1)! E^-z Sum[z^k/k!, {k, 0, n - 1}] (8.6's answers: Int[Gamma[1, a x]/x] is
# ExpIntegralEi[-a x])
function _gamma(as...)
    length(as) == 2 || return apply_function(:gamma, Sym[_sym(a) for a in as])
    n, z = _sym(as[1]), _sym(as[2])
    (_isinteger(n) && 1 <= _rat(n) <= 20) || return apply_function(:gamma, Sym[n, z])
    k = Int(_rat(n))
    factorial(big(k - 1)) * exp(-z) * sum(z^i / factorial(big(i)) for i in 0:k-1)
end
FUNCS["Gamma"] = _gamma
# ExpIntegralE[-n, z], n >= 0 an integer, likewise: Gamma[n + 1, z]/z^(n + 1)
function _expint(n, z)
    n, z = _sym(n), _sym(z)
    (_isinteger(n) && -20 <= _rat(n) <= 0) || return apply_function(:expint, Sym[n, z])
    k = -Int(_rat(n))
    _gamma(Sym(k + 1), z) / z^(k + 1)
end
FUNCS["ExpIntegralE"] = _expint
