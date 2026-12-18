# Special functions in RUBI's answers that SymJ does not have, registered with SymJ (a
# numeric value and partial derivatives), so answers that use them can be evaluated and
# checked. Registered when the package is loaded (__init__): SymJ's registry is a
# global of SymJ, and changes made while precompiling this package would not be kept.
#
#   logint(x)              li(x) = Ei(log x), RUBI's LogIntegral
#   sinhint(x), coshint(x) Shi, Chi, RUBI's SinhIntegral, CoshIntegral (the names of
#                          SymJ's RischIntegrate extension, which registers them too)
#   EllipticF(φ, m), EllipticE(φ, m), EllipticE(m), EllipticPi(n, φ, m), EllipticPi(n, m)
#                          incomplete and complete elliptic integrals, in Mathematica's
#                          convention (parameter m = k²), by quadrature of their
#                          defining integrals
#   HypergeometricPFQ(p, q, a1, …, ap, b1, …, bq, z)
#                          the generalized hypergeometric function pFq(a; b; z),
#                          Mathematica's HypergeometricPFQ[{a1, …}, {b1, …}, z] with the
#                          lists' lengths first (SymJ's functions take arguments, not lists)

import SpecialFunctions as SF
import QuadGK
import HypergeometricFunctions as HF

# HypergeometricPFQ[{a…}, {b…}, z] as HypergeometricPFQ(p, q, a…, b…, z). (Its lists are
# what SymJOSR's generic function heads could not take: 16 rules of 8.1–8.6 and of the
# inverse functions failed in their results, and 27 of RUBI's answers use it.)
FUNCS["HypergeometricPFQ"] = function (a, b, z)
    as = a isa AbstractVector ? a : Any[a]
    bs = b isa AbstractVector ? b : Any[b]
    apply_function(:HypergeometricPFQ, Sym[Sym(length(as)), Sym(length(bs)), _s.(as)..., _s.(bs)..., _s(z)])
end
_pfq_parts(args) = (p = Int(args[1]); q = Int(args[2]); (args[3:2+p], args[3+p:2+p+q], args[end]))
# (where an answer is checked, _verify, SymJ's slow careful pFq, its values remembered:
# HypergeometricFunctions can be wrong near special values)
function _pfq_value(args...)
    a, b, z = _pfq_parts(args)
    SymJ._ACCURATE_HYPERGEOMETRIC[] ? SymJ.accurate_pFq(Tuple(a), Tuple(b), z) : HF.pFq(Tuple(a), Tuple(b), z)
end

# ∫₀^φ g(sin²θ, sqrt(1 - m sin²θ)) dθ. The square root is the principal one, as in the
# derivatives below: +i sqrt(m sin²θ - 1) where m sin²θ > 1. (SymJ evaluates with complex
# numbers, and there 1 - m sin²θ can be -c - 0.0im, whose sqrt is -i sqrt(c).)
_real_if(z) = z isa Complex && iszero(imag(z)) ? real(z) : z
function _quad_sin2(g, φ, m)
    φ, m = _real_if(float(φ)), _real_if(float(m))
    φ == 0 && return zero(φ)
    φ isa Real && m isa Real && m > 1 && return _quad_sin2_real(g, φ, m)
    f = s -> (s2 = sin(s * φ)^2; w = 1 - m * s2; g(s2, sqrt(w isa Complex ? w + 0im : w)))
    φ * first(QuadGK.quadgk(f, 0, 1; rtol = 1e-13))                # along the segment from 0 to φ
end
# φ real, m > 1: the root is zero at φ0 = asin(1/sqrt(m)), where 1/root is infinite. By the
# symmetry about 0 and the period π only [0, π/2] is needed. With θ = φ0 ∓ t² the integrand
# is bounded, and 1 - m sin²θ = ±m sin(t²) sin(2φ0 ∓ t²) has no cancellation.
function _quad_sin2_real(g, φ, m)
    k = round(φ / π)
    k == 0 || return _quad_sin2_real(g, φ - k * π, m) + 2k * _quad_sin2_real(g, oftype(φ, π) / 2, m)
    φ < 0 && return -_quad_sin2_real(g, -φ, m)
    φ0 = asin(1 / sqrt(m))
    quad(f, a, b) = first(QuadGK.quadgk(f, a, b; rtol = 1e-13))
    below = t -> 2t * g(sin(φ0 - t^2)^2, sqrt(m * sin(t^2) * sin(2φ0 - t^2)))
    φ <= φ0 && return quad(below, sqrt(φ0 - φ), sqrt(φ0))
    above = t -> 2t * g(sin(φ0 + t^2)^2, im * sqrt(m * sin(t^2) * sin(2φ0 + t^2)))
    quad(below, zero(φ0), sqrt(φ0)) + quad(above, zero(φ0), sqrt(φ - φ0))
end

_ellF(φ, m) = _quad_sin2((s, r) -> 1 / r, φ, m)
_ellE(φ, m) = _quad_sin2((s, r) -> r, φ, m)
_ellPi(n, φ, m) = _quad_sin2((s, r) -> 1 / ((1 - n * s) * r), φ, m)

_symE(args...) = apply_function(:EllipticE, Sym[args...])
_symF(args...) = apply_function(:EllipticF, Sym[args...])

# ∂F/∂m, ∂E/∂m for the incomplete integrals (DLMF 19.4.2 and 19.4.1, in m = k²)
_dF_dm(φ, m) = _symE(φ, m) / (2m * (1 - m)) - _symF(φ, m) / (2m) -
    sin(2φ) / (4 * (1 - m) * sqrt(1 - m * sin(φ)^2))
_dE_dm(φ, m) = (_symE(φ, m) - _symF(φ, m)) / (2m)

# Shi and Chi, at complex arguments too: SF.expinti has only real methods, so answers with
# Shi or Chi of a complex argument could not be evaluated (7.1.5 #318, 1/(a + b asinh(d x^2 + i))).
# By Ein(z) = E1(z) + log z + γ, which is entire: Shi(z) = (Ein(z) - Ein(-z))/2 and
# Chi(z) = γ + log z - (Ein(z) + Ein(-z))/2 (principal log); for |z| <= 1, where these
# cancel, by the series. At real arguments as before, Chi(x < 0) complex.
const _EULER_GAMMA = Base.MathConstants.eulergamma
_ein(z) = SF.expint(z) + log(z) + _EULER_GAMMA
# (Shi(z), Chi(z) - γ - log z) for |z| <= 1: the sums of z^n/(n n!) for odd and even n
function _shi_chi_series(z)
    t, shi, chi = z, z, zero(z)
    for n in 2:30                      # z^30/(30 30!) < 1e-33
        t *= z / n
        isodd(n) ? (shi += t / n) : (chi += t / n)
    end
    shi, chi
end
_shi(z::Number) = abs(z) <= 1 ? _shi_chi_series(z)[1] : _shi_far(z)
_shi_far(x::Real) = x < 0 ? -_shi_far(-x) : (SF.expinti(x) + SF.expint(x)) / 2
_shi_far(z::Complex) = iszero(imag(z)) ? complex(_shi_far(real(z))) : (_ein(z) - _ein(-z)) / 2
_chi(x::Real) = x < 0 ? _chi(complex(x)) : abs(x) <= 1 ? _EULER_GAMMA + log(x) + _shi_chi_series(x)[2] :
    (SF.expinti(x) - SF.expint(x)) / 2
_chi(z::Complex) = iszero(imag(z)) && real(z) > 0 ? complex(_chi(real(z))) :
    abs(z) <= 1 ? _EULER_GAMMA + log(z) + _shi_chi_series(z)[2] : _EULER_GAMMA + log(z) - (_ein(z) + _ein(-z)) / 2

function _register_functions()
    reg(name; kw...) = SymJ.register_function!(name; kw...)
    reg(:logint; julia = x -> SF.expinti(log(x)), diff = (args, i) -> 1 / log(args[1]))
    if !haskey(SymJ.FUNCTION_RULES, :sinhint)      # (as SymJ's RischIntegrate extension)
        reg(:sinhint; julia = _shi, diff = (args, i) -> sinh(args[1]) / args[1])
        reg(:coshint; julia = _chi, diff = (args, i) -> cosh(args[1]) / args[1])
    end
    reg(:EllipticF; julia = _ellF, diff = function (args, i)
        φ, m = args
        i == 1 ? 1 / sqrt(1 - m * sin(φ)^2) : _dF_dm(φ, m)
    end)
    reg(:EllipticE; julia = (a...) -> length(a) == 1 ? _ellE(π / 2, a[1]) : _ellE(a...),
        diff = function (args, i)
            length(args) == 1 && return nothing              # complete E(m): not needed yet
            φ, m = args
            i == 1 ? sqrt(1 - m * sin(φ)^2) : _dE_dm(φ, m)
        end)
    # d/dz pFq(a; b; z) = (∏a / ∏b) pFq(a + 1; b + 1; z)
    reg(:HypergeometricPFQ; julia = _pfq_value, diff = function (args, i)
        i == length(args) || return nothing                  # in z only
        p, q = Int(_rat(args[1])), Int(_rat(args[2]))
        a, b, z = args[3:2+p], args[3+p:2+p+q], args[end]
        prod(a; init = SymJ.ONE) / prod(b; init = SymJ.ONE) *
            apply_function(:HypergeometricPFQ, Sym[args[1], args[2], (a .+ 1)..., (b .+ 1)..., z])
    end)
    reg(:EllipticPi; julia = (a...) -> length(a) == 2 ? _ellPi(a[1], π / 2, a[2]) : _ellPi(a...),
        diff = function (args, i)
            (length(args) == 3 && i == 2) || return nothing  # only ∂/∂φ
            n, φ, m = args
            1 / ((1 - n * sin(φ)^2) * sqrt(1 - m * sin(φ)^2))
        end)
    nothing
end
