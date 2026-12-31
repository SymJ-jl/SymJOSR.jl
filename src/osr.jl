# The meaning of OSR expressions in SymJ.
#
# OSRIntegrationBase reads and evaluates OSR expressions (rules, their constraints and
# results). What a head means here is a registry,
#
#   FUNCS[head] = f(args...)          arguments evaluated first
#
# so supporting another RUBI predicate or utility is one entry. Heads with arguments that
# are not evaluated first (And, If, With, Int, ...) are the base's. A rule that uses a head
# in neither is not loaded (see `unsupported_heads`).

using SymJ: Sym, apply_function
import OSRIntegrationBase as OSR
using OSRIntegrationBase: OSRError, FuncName, TimedOut, isapp, head, args, wildcard

const FUNCS = Dict{String,Function}()

"""
    SymJOSR.@osrfunc Name(args...) = body
    SymJOSR.@osrfunc Name = f

Register the meaning of the OSR head `Name` (arguments evaluated first).
"""
macro osrfunc(ex)
    if ex isa Expr && ex.head === :(=) && ex.args[1] isa Symbol
        return esc(:($FUNCS[$(string(ex.args[1]))] = $(ex.args[2])))
    end
    (ex isa Expr && ex.head in (:(=), :function)) || error("@osrfunc: Name(args) = body")
    sig, body = ex.args
    name = sig.args[1]
    esc(:($FUNCS[$(string(name))] = ($(sig.args[2:end]...),) -> $body))
end

# the integration variable inside the rule engine: the user's variable is renamed to it
# before matching, so patterns hold it as a literal and FreeQ[_, x] is a free-of test
const XNAME = :𝓍
const X = Sym(XNAME)

# constants and names that stand for values
const ATOMS = Dict{String,Any}(
    "Pi" => SymJ.PI, "E" => SymJ.E, "ImaginaryI" => Sym(im), "I" => Sym(im),
    "True" => true, "False" => false, "EulerGamma" => Sym(Base.MathConstants.eulergamma),
    "Infinity" => Sym(Inf), "\$UseGamma" => false,
    # RUBI's step display, which Block turns off around an Int (4.7.5 #72)
    "\$ShowSteps" => false, "\$StepCounter" => nothing, "Null" => nothing,
)

# a head slot's binding applied to arguments
_applyhead(f::FuncName, vs) = FUNCS[f.name](vs...)
_applyhead(f, vs) = Sym(f(vs...))
truthy(b::Bool) = b
truthy(x) = false

# ---- patterns

"""
    to_pattern_expr(n) -> Expr

The SymJ pattern (as a quoted expression for `SymJ.pattern`) of an OSR integrand
pattern. The integration variable, `x_` or `x`, becomes the literal `$XNAME`.
"""
pat(n::Integer) = n
function pat(n::AbstractString)
    w = wildcard(n)
    if w !== nothing
        name, kind, typ = w
        name === :x && return XNAME
        s = kind === :optional ? :(!$name) : name
        typ === nothing || (s = Expr(:(::), s, _typepred(typ)))
        return :(~$s)
    end
    n == "x" && return XNAME
    v = get(ATOMS, n, nothing)
    v isa Sym && return v
    throw(OSRError("pattern: unknown name $n"))
end
function pat(n::AbstractVector)
    isapp(n) || throw(OSRError("pattern: a list"))
    h = head(n)
    h == "Apply" && return _pat_apply(args(n))          # f_[x_], Derivative[n][f_][x_]
    as = [pat(a) for a in args(n)]
    # an optional factor, b. in b.*x, has the default 1, and the term is not optional: in
    # Mathematica a_ + b_.*x_ needs a term in x. SymJ lets the term ~!b*x of a sum be
    # absent with b = 0, so b is required to be nonzero. (Without it, (a + b x)(c + d)/e
    # matched (a + b x)^m (c + d x)^n (e + f x)^p with b = d = 0, and 1.1.1.3 #1 rewrote
    # the integrand to itself.)
    h == "Multiply" && return Expr(:call, :*, (_nonzero_factor(a, x) for (a, x) in zip(args(n), as))...)
    h == "Add" && return Expr(:call, :+, as...)
    h == "Power" && return Expr(:call, :^, as...)
    h == "Rational" && return Expr(:call, ://, as...)
    h == "Complex" && return _pat_complex(args(n))
    w = wildcard(h)
    if w !== nothing && w[2] === :blank         # F_[u]: a head slot
        return Expr(:call, :(~$(w[1])), as...)
    end
    f = get(PATTERN_HEADS, h, nothing)
    f === nothing && throw(OSRError("pattern: unsupported head $h"))
    Expr(:call, f, as...)
end

# Complex[a, b]: the number a + b i; Complex[0, fz_], an imaginary number, as i*fz with fz
# optional (default 1: i*x has fz = 1). SymJ's matcher splits a product's coefficient, so
# i*fz matches 3i (fz = 3) and the i*b of i*b*x (fz = b, where Mathematica binds fz = 1 and
# b to the factor beside it: the rules use the product of the two).
function _pat_complex(as)
    length(as) == 2 || throw(OSRError("pattern: Complex with $(length(as)) arguments"))
    re, ib = as
    re isa Real && ib isa Real && return Sym(re) + Sym(ib) * Sym(im)
    w = ib isa AbstractString ? wildcard(ib) : nothing
    (re == 0 && w !== nothing) || throw(OSRError("pattern: unsupported Complex"))
    :($(Sym(im)) * ~(!$(w[1])))
end

function _nonzero_factor(n, p)
    w = n isa AbstractString ? wildcard(n) : nothing
    (w === nothing || w[2] !== :optional || w[1] === :x) && return p
    :(~(!$(Expr(:(::), w[1], _isnonzero))))           # ~!b::f is ~(!(b::f))
end
_isnonzero(v) = !(v isa Sym && iszero(v))

_typepred(t) =t == "integer" ? _isexactint : t == "rational" ? _isexactrat :
    t == "symbol" ? (v -> v isa Sym && issym(v)) :
    throw(OSRError("pattern: unknown wildcard type $t"))

_isexactint(v) = v isa Sym && isnum(v) && SymJ.isexact(numval(v)) && isinteger(v)
_isexactrat(v) = v isa Sym && isnum(v) && SymJ.isexact(numval(v)) && isreal(numval(v))
pat(n::Sym) = n                      # a value put in a pattern (MatchQ)
