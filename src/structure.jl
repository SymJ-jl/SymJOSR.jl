# RUBI's structural predicates on linear, quadratic and binomial forms, and the
# "integrable in terms of non-hypergeometric functions" tests that rule files define
# for themselves (IntLinearQ in 1.1.1.2, IntBinomialQ in 1.1.3.2-1.1.3.4,
# IntQuadraticQ in 1.2.1.2). After IntegrationUtilityFunctions.m, RUBI 4.16.1.
#
# The *MatchQ predicates are syntactic in RUBI (MatchQ on the expression as it stands),
# so here they read SymJ's canonical form: a number is distributed over a sum (2(x+1)
# is 2x + 2), a symbol is not (c(x+1) stays a product), much as in Mathematica.

_each(f, u) = u isa AbstractVector ? all(f, u) : f(u)

# u = c x^k with c free of x: (c, k), or nothing. (x alone: (1, 1).)
function _monomial(u::Sym, x::Sym)
    _free(u, x) && return (u, SymJ.ZERO)
    isequal(u, x) && return (SymJ.ONE, SymJ.ONE)
    u.kind == SymJ.POW && isequal(u.args[1], x) && _free(u.args[2], x) && return (SymJ.ONE, u.args[2])
    u.kind == SymJ.MUL || return nothing
    c, w = FUNCS["FreeFactors"](u, x), FUNCS["NonfreeFactors"](u, x)
    isequal(w, u) && return nothing        # no constant factor: not c x^k
    m = _monomial(w, x)
    m === nothing ? nothing : (c * m[1], m[2])
end

# the terms of u as monomials in x: Dict(k => c), or nothing when a term is not one
function _monomials(u::Sym, x::Sym)
    out = Dict{Sym,Sym}()
    for t in _terms(u)
        m = _monomial(t, x)
        m === nothing && return nothing
        out[m[2]] = get(out, m[2], SymJ.ZERO) + m[1]
    end
    out
end

# LinearMatchQ[u, x]: u is a. + b.*x (b.*x present)
_linear_match(u, x) = (ms = _monomials(_s(u), x); ms !== nothing && haskey(ms, SymJ.ONE) &&
    all(k -> iszero(k) || isone(k), keys(ms)))
# QuadraticMatchQ[u, x]: a. + b.*x + c.*x^2 or a. + c.*x^2 (c.*x^2 present)
_quadratic_match(u, x) = (ms = _monomials(_s(u), x); ms !== nothing && haskey(ms, Sym(2)) &&
    all(k -> iszero(k) || isone(k) || isequal(k, Sym(2)), keys(ms)))
# BinomialMatchQ[u, x]: a. + b.*x^n. (n free of x, b.*x^n present)
_binomial_match(u, x) = (ms = _monomials(_s(u), x); ms !== nothing &&
    count(k -> !iszero(k), keys(ms)) == 1)

FUNCS["LinearMatchQ"] = (u, x) -> _each(v -> _linear_match(v, _s(x)), u)
FUNCS["QuadraticMatchQ"] = (u, x) -> _each(v -> _quadratic_match(v, _s(x)), u)
FUNCS["BinomialMatchQ"] = (u, x) -> _each(v -> _binomial_match(v, _s(x)), u)

# BinomialParts[u, x]: (a, b, n) with u = a + b x^n, n ≠ 0, a and b free of x; or nothing.
# (RUBI's case of a product of two binomials, (a + b x^m)(c + d x^n) with a d + b c = 0
# and the like, is not done: such a u is not a binomial here. An approximation.)
function _binomial_parts(u::Sym, x::Sym)
    _free(u, x) && return nothing
    ms = _monomials(u, x)
    ms === nothing && return nothing
    ks = [k for k in keys(ms) if !iszero(k)]
    length(ks) == 1 || return nothing
    k = only(ks)
    (get(ms, SymJ.ZERO, SymJ.ZERO), ms[k], k)
end

FUNCS["BinomialQ"] = function (u, x, n = nothing)
    _each(u) do v
        p = _binomial_parts(_s(v), _s(x))
        p !== nothing && (n === nothing || isequal(p[3], _s(n)))
    end
end
FUNCS["BinomialParts"] = (u, x) -> (p = _binomial_parts(_s(u), _s(x));
    p === nothing ? false : Any[p...])

# LinearPairQ[u, v, x]: u and v linear in x, u ≠ x, proportional
FUNCS["LinearPairQ"] = function (u, v, x)
    L, C = FUNCS["LinearQ"], FUNCS["Coefficient"]
    L(u, x) && L(v, x) && !_eq(u, x) &&
        _eq(C(u, x, Sym(0)) * C(v, x, Sym(1)) - C(u, x, Sym(1)) * C(v, x, Sym(0)), Sym(0))
end

# RationalFunctionQ[u, x]: built from x and constants with +, * and integer powers
function _rational_function(u, x)
    u isa Sym || return true
    _free(u, x) && return true
    u.kind == SymJ.SYMBOL && return true
    u.kind == SymJ.POW && return _isinteger(u.args[2]) && _rational_function(u.args[1], x)
    u.kind == SymJ.ADD && return all(t -> _rational_function(t, x), _terms(u))
    u.kind == SymJ.MUL && return all(t -> _rational_function(t, x), _factors(u))
    false
end
FUNCS["RationalFunctionQ"] = (u, x) -> _rational_function(u, _s(x))

# ---- integrable without hypergeometric (Appell) functions: the rule files' own tests

_IQ(us...) = FUNCS["IntegersQ"](us...)
_E(u, v) = _eq(u, v)
_IGt(u, n) = FUNCS["IGtQ"](_s(u), Sym(n))
_ILt(u, n) = FUNCS["ILtQ"](_s(u), Sym(n))

# IntLinearQ[a, b, c, d, m, n, x]: (a + b x)^m (c + d x)^n (1.1.1.2)
FUNCS["IntLinearQ"] = (a, b, c, d, m, n, x) ->
    _IGt(m, 0) || _IGt(n, 0) || _IQ(3m, 3n) || _IQ(4m, 4n) || _IQ(2m, 6n) || _IQ(6m, 2n) ||
    _ILt(m + n, -1) || _isinteger(m + n) && _isrational(m)

FUNCS["IntBinomialQ"] = function (args...)
    if length(args) == 7          # (c x)^m (a + b x^n)^p (1.1.3.2)
        a, b, c, n, m, p, x = args
        return _IGt(p, 0) || _isrational(m) && _IQ(n, 2p) || _isinteger((m + 1) / n + p) ||
            (_E(n, 2) || _E(n, 4)) && _IQ(2m, 4p) ||
            _E(n, 2) && _isinteger(6p) && (_isinteger(m) || _isinteger(m - p))
    elseif length(args) == 8      # (a + b x^n)^p (c + d x^n)^q (1.1.3.3)
        a, b, c, d, n, p, q, x = args
        return _IQ(p, q) || _IGt(p, 0) || _IGt(q, 0) ||
            (_E(n, 2) || _E(n, 4)) && (_IQ(p, 4q) || _IQ(4p, q)) ||
            _E(n, 2) && (_IQ(2p, 2q) || _IQ(3p, q) && _E(b * c + 3a * d, 0) ||
                         _IQ(p, 3q) && _E(3b * c + a * d, 0)) ||
            _E(n, 3) && (_IQ(p + 1 // 3, q) || _IQ(q + 1 // 3, p)) ||
            _E(n, 3) && (_IQ(p + 2 // 3, q) || _IQ(q + 2 // 3, p)) && _E(b * c + a * d, 0)
    elseif length(args) == 10     # (e x)^m (a + b x^n)^p (c + d x^n)^q (1.1.3.4)
        a, b, c, d, e, m, n, p, q, x = args
        return _IQ(p, q) || _IGt(p, 0) || _IGt(q, 0) ||
            _E(n, 2) && (_IQ(m, 2p, 2q) || _IQ(2m, p, 2q) || _IQ(2m, 2p, q)) ||
            _E(n, 4) && (_IQ(m, p, 2q) || _IQ(m, 2p, q)) ||
            _E(n, 2) && _IQ(m / 2, p + 1 // 3, q) && (_E(b * c + 3a * d, 0) || _E(b * c - 9a * d, 0)) ||
            _E(n, 2) && _IQ(m / 2, q + 1 // 3, p) && (_E(a * d + 3b * c, 0) || _E(a * d - 9b * c, 0)) ||
            _E(n, 3) && _IQ((m - 1) / 3, q, p - 1 // 2) &&
                (_E(b * c - 4a * d, 0) || _E(b * c + 8a * d, 0) || _E(b^2 * c^2 - 20a * b * c * d - 8a^2 * d^2, 0)) ||
            _E(n, 3) && _IQ((m - 1) / 3, p, q - 1 // 2) &&
                (_E(4b * c - a * d, 0) || _E(8b * c + a * d, 0) || _E(8b^2 * c^2 + 20a * b * c * d - a^2 * d^2, 0)) ||
            _E(n, 3) && (_IQ(m, q, 3p) || _IQ(m, p, 3q)) && _E(b * c + a * d, 0) ||
            _E(n, 3) && (_IQ((m + 2) / 3, p + 2 // 3, q) || _IQ((m + 2) / 3, q + 2 // 3, p)) ||
            _E(n, 3) && (_IQ(m / 3, p + 1 // 3, q) || _IQ(m / 3, q + 1 // 3, p))
    end
    throw(OSRError("IntBinomialQ with $(length(args)) arguments"))
end

# IntQuadraticQ[a, b, c, d, e, m, p, x]: (d + e x)^m (a + b x + c x^2)^p (1.2.1.2)
FUNCS["IntQuadraticQ"] = (a, b, c, d, e, m, p, x) ->
    _isinteger(p) || _IGt(m, 0) || _IQ(2m, 2p) || _IQ(m, 4p) ||
    _IQ(m, p + 1 // 3) && (_E(c^2 * d^2 - b * c * d * e + b^2 * e^2 - 3a * c * e^2, 0) ||
                          _E(c^2 * d^2 - b * c * d * e - 2b^2 * e^2 + 9a * c * e^2, 0))

# ---- polynomial division

function _divrem(u, v, x)
    x = _s(x)
    p, q = SymJ.Poly(expand(_s(u)), x), SymJ.Poly(expand(_s(v)), x)
    d, r = divrem(p, q)
    Sym(d), Sym(r)
end
FUNCS["PolynomialQuotient"] = (u, v, x) -> _divrem(u, v, x)[1]
FUNCS["PolynomialRemainder"] = (u, v, x) -> _divrem(u, v, x)[2]
# PolyGCD[u, v, x]: the gcd of the polynomials u and v in x, without its factors free of x
# (RUBI: NonfreeFactors[PolynomialGCD[u, v], x]). SymJ's gcd expands the content into the
# terms (3a x + 3a), so the gcd of the coefficients in x is divided out first.
function _poly_gcd(u, v, x)
    u, v, x = _s(u), _s(v), _s(x)
    g = expand(gcd(expand(u), expand(v)))
    has(g, x) || return SymJ.ONE
    c = reduce(gcd, Sym.(SymJ.coefficients(SymJ.Poly(g, x))))
    FUNCS["NonfreeFactors"](expand(g / c), x)
end
FUNCS["PolyGCD"] = _poly_gcd

# ---- functions as values: TrigQ[F], HyperbolicQ[F] (F a head slot's binding)

# the name of a function given as a value: a head slot binds a Julia function (sin) or a
# SymFunction; a name in a rule is a FuncName; an application, its head
_fname(f::Function) = nameof(f)
_fname(f::SymJ.SymFunction) = f.name
_fname(f::FuncName) = get(FUNCTION_NAMES, f.name, Symbol(f.name))
_fname(f::Sym) = f.kind == SymJ.FN ? f.name : nothing
_fname(f) = nothing

const _TRIG = (:sin, :cos, :tan, :cot, :sec, :csc)

# ExpandTrigExpand[u, F, v, m, n, x]: F[n v]^m written in F and its cofunction of v by the
# multiple-angle formulas (Mathematica's TrigExpand), expanded, each term times u (4.7.6
# and 6.7.6: (e + f x)^m sin(3 (c + d x)) csc(c + d x))
const _TAU = SymJ.Sym(:τ)
function _expand_trig_expand(u, F, v, m, n, x)
    g = _fname(F)
    g === nothing && throw(OSRError("ExpandTrigExpand: not a function"))
    w = expand(SymJ.expand_trig(apply_function(g, Sym[_s(n) * _TAU]))^_s(m))
    w = subs(w, _TAU => _s(v))
    u = _s(u)
    w.kind == SymJ.ADD ? sum(u * t for t in _terms(w); init = SymJ.ZERO) : u * w
end
FUNCS["ExpandTrigExpand"] = _expand_trig_expand
const _HYPERBOLIC = (:sinh, :cosh, :tanh, :coth, :sech, :csch)
FUNCS["TrigQ"] = u -> _fname(u) in _TRIG
FUNCS["HyperbolicQ"] = u -> _fname(u) in _HYPERBOLIC

FUNCS["IndependentQ"] = (u, x) -> FUNCS["FreeQ"](u, x)

# InverseFunctionFreeQ[u, x]: x is not inside an inverse function (log, inverse trig and
# hyperbolic functions, polylog) or a ₂F₁
const _INVERSE = (:log, :asin, :acos, :atan, :acot, :asec, :acsc, :asinh, :acosh, :atanh,
    :acoth, :asech, :acsch, :li, :_₂F₁, :appellf1)
function _inverse_function_free(u, x)
    u isa Sym || return true
    u.kind == SymJ.FN && u.name in _INVERSE && return !has(u, x)
    all(a -> _inverse_function_free(a, x), u.args) && all(a -> _inverse_function_free(a, x), u.exps)
end
FUNCS["InverseFunctionFreeQ"] = (u, x) -> _inverse_function_free(_s(u), _s(x))
# InverseFunctionQ[u]: u is a log, an inverse trig or hyperbolic function, or a polylog
FUNCS["InverseFunctionQ"] = function (u)
    v = _s(u)
    v.kind == SymJ.FN && v.name in _INVERSE && !(v.name in (:_₂F₁, :appellf1))
end

# ---- KnownTrigIntegrandQ[list, u, x]: u is one of the forms of trig integrand RUBI
# integrates, (a + b F[e + f x])^m (A + B F[e + f x] + C F[e + f x]^2) and its special
# cases, with F in list (the MatchQ patterns of IntegrationUtilityFunctions.m)

const _KTI = Ref{Any}(nothing)
function _known_trig_patterns()
    _KTI[] === nothing || return _KTI[]
    arg = Any["Add", "e.", Any["Multiply", "f.", "x_"]]
    F = Any["func_", arg]
    base = Any["Power", Any["Add", "a.", Any["Multiply", "b.", F]], "m."]
    quad2 = Any["Add", "A.", Any["Multiply", "C.", Any["Power", F, 2]]]
    quad3 = Any["Add", "A.", Any["Multiply", "B.", F], Any["Multiply", "C.", Any["Power", F, 2]]]
    lin = Any["Add", "A.", Any["Multiply", "B.", F]]
    forms = Any[base, Any["Multiply", base, lin], quad2, quad3, Any["Multiply", base, quad2], Any["Multiply", base, quad3]]
    _KTI[] = [SymJ.pattern(pat(p)) for p in forms]
end

function _known_trig_integrand(list, u, x)
    u = _s(u)
    isone(u) && return true
    names = Set(_fname(f) for f in list)
    for p in _known_trig_patterns(), m in eachmatch(p, u)
        _fname(m[:func]) in names || continue
        all(k -> k === :func || !has(_s(m[k]), _s(x)), keys(m)) && return true
    end
    false
end
FUNCS["KnownTrigIntegrandQ"] = (list, u, x) -> _known_trig_integrand(list, u, x)
FUNCS["KnownSineIntegrandQ"] = (u, x) -> _known_trig_integrand((sin, cos), u, x)
FUNCS["KnownSecantIntegrandQ"] = (u, x) -> _known_trig_integrand((sec, csc), u, x)
FUNCS["KnownTangentIntegrandQ"] = (u, x) -> _known_trig_integrand((tan,), u, x)
FUNCS["KnownCotangentIntegrandQ"] = (u, x) -> _known_trig_integrand((cot,), u, x)

# ---- hyperbolic functions as trig functions of imaginary arguments
#
# RUBI 4.16.1 integrates hyperbolic functions of linear arguments with its trig rules:
# the first rule of 4.1.0.1, Int[u_, x_] := Int[DeactivateTrig[u, x], x] /;
# FunctionOfTrigOfLinearQ[u, x], replaces sinh(v) with -i sin(i v), and so on (RUBI's
# inert lower-case trig functions, which are SymJ's ordinary ones here). OSR does not
# have that rule (it is wrapped in If[$LoadShowSteps, ...]): HOST_MISSING in
# src/sums.jl stands in for it.

# a hyperbolic function's trig form: f(v) = c * g(i v)
const _HYP_TO_TRIG = Dict(:sinh => (:sin, -im), :cosh => (:cos, 1), :tanh => (:tan, -im),
    :coth => (:cot, im), :sech => (:sec, 1), :csch => (:csc, im))

_linear_in(v, x) = FUNCS["LinearQ"](v, x)

function _deactivate_trig(u, x)
    u isa Sym || return u
    # an integer negative power of a hyperbolic function as a power of its reciprocal,
    # as Mathematica has it (1/Cosh[x] is Sech[x]), before the conversion
    if u.kind == SymJ.POW && u.args[1].kind == SymJ.FN && u.args[1].name in _HYPERBOLIC &&
            _isinteger(u.args[2]) && _rat(u.args[2]) < 0
        b = u.args[1]
        return _deactivate_trig(apply_function(_RECIP[b.name], Sym[b.args[1]])^(-u.args[2]), x)
    end
    if u.kind == SymJ.FN && haskey(_HYP_TO_TRIG, u.name) && length(u.args) == 1 && _linear_in(u.args[1], x)
        g, c = _HYP_TO_TRIG[u.name]
        return Sym(c) * apply_function(g, Sym[expand(Sym(im) * u.args[1])])
    end
    isempty(u.args) && return u
    SymJ._rw_parts(a -> _deactivate_trig(a, x), u)
end
# UnifyInertTrigFunction, in part: RUBI's sine rules integrate cos(v) as sin(v + π/2)
# (4.1.1.1: Int[sin[c + Pi/2 + d x]] := Sin[c + d x]/d). An integrand with cos or sec but
# no sin or csc is written that way: cos(v) = sin(v + π/2), sec(v) = csc(v + π/2),
# tan(v) = -cot(v + π/2), cot(v) = -tan(v + π/2). (RUBI's 75 cases also rewrite some
# products of both; those are left as they are: approximation.)
const _SHIFT = Dict(:cos => (:sin, 1), :sec => (:csc, 1), :tan => (:cot, -1), :cot => (:tan, -1))
function _trig_names!(out, u)
    u isa Sym || return out
    u.kind == SymJ.FN && u.name in _TRIG && push!(out, u.name)
    foreach(a -> _trig_names!(out, a), u.args)
    foreach(a -> _trig_names!(out, a), u.exps)
    out
end
function _shift_cos(u, x)
    u isa Sym || return u
    if u.kind == SymJ.FN && haskey(_SHIFT, u.name) && length(u.args) == 1 && _linear_in(u.args[1], x)
        g, c = _SHIFT[u.name]
        return Sym(c) * apply_function(g, Sym[u.args[1] + SymJ.PI / 2])
    end
    isempty(u.args) && return u
    SymJ._rw_parts(a -> _shift_cos(a, x), u)
end
# the arguments of the trig functions in u are linear in x and multiples of one another
# by rational numbers
function _trig_args!(out, u)
    u isa Sym || return out
    u.kind == SymJ.FN && u.name in _TRIG && length(u.args) == 1 && push!(out, u.args[1])
    foreach(a -> _trig_args!(out, a), u.args)
    foreach(a -> _trig_args!(out, a), u.exps)
    out
end
function _commensurate_trig(u, x)
    vs = _trig_args!(Sym[], u)
    isempty(vs) && return false
    v = :null
    for w in vs
        v = _function_of_trig(apply_function(:sin, Sym[w]), v, x)
        v === false && return false
    end
    true
end
_shift_only(u, x, names) = u isa Sym && !isempty(u.args) ?
    (u.kind == SymJ.FN && u.name in names && length(u.args) == 1 && _linear_in(u.args[1], x) ?
        _shift_cos(u, x) : SymJ._rw_parts(a -> _shift_only(a, x, names), u)) : u
function _unify_inert_trig(u, x)
    ns = _trig_names!(Set{Symbol}(), u)
    isempty(ns) && return u
    _commensurate_trig(u, x) || return u
    # only cos and sec: sines; only cot: tangents. (Mixed forms such as sec^m (a + b tan)^n
    # or cot^n (a + b csc)^m have their own rules, 4.3.1.2 and 4.6.1.4, and are left as
    # they are.)
    w = _unify_powers(u, x)
    w === nothing || return w
    issubset(ns, (:cos, :sec)) && return _shift_cos(u, x)
    ns == Set([:cot]) && return _shift_only(u, x, (:cot,))
    _unify_mixed(u, x, ns)
end

# The rest of RUBI's cases that apply to products: when every trig function in a sum is
# cos or sec, or every one is cot, all the trig functions of the one argument are shifted
# by π/2, so the sums are in sin and csc, or in tan, and the rules for those apply:
# (g sin)^p (a + b sec)^m -> (g cos[v - π/2])^p (a - b csc[v - π/2])^m (4.5.1.3 by way of
# its cos-csc rules), (g tan)^p (a + b sec)^m -> (-g cot[v + π/2])^p (a + b csc[v + π/2])^m.
# The shift is down when a factor outside the sums is sin or csc, as RUBI has it (the
# factor stays positive), and up otherwise. Sums in sin, csc or tan, or in both kinds,
# are left as they are.
const _SHIFT_UP = Dict(:cos => (:sin, 1), :sec => (:csc, 1), :sin => (:cos, -1), :csc => (:sec, -1),
    :tan => (:cot, -1), :cot => (:tan, -1))
const _SHIFT_DOWN = Dict(:cos => (:sin, -1), :sec => (:csc, -1), :sin => (:cos, 1), :csc => (:sec, 1),
    :tan => (:cot, -1), :cot => (:tan, -1))
function _sum_trig_names!(out, u, x, insum = false)
    u isa Sym || return out
    insum |= u.kind == SymJ.ADD && has(u, x)
    insum && u.kind == SymJ.FN && u.name in _TRIG && push!(out, u.name)
    foreach(a -> _sum_trig_names!(out, a, x, insum), u.args)
    foreach(a -> _sum_trig_names!(out, a, x, insum), u.exps)
    out
end
function _shift_trig(u, x, table)
    u isa Sym || return u
    if u.kind == SymJ.FN && haskey(table, u.name) && length(u.args) == 1 && _linear_in(u.args[1], x)
        g, c = table[u.name]
        return Sym(c) * apply_function(g, Sym[u.args[1] + (table === _SHIFT_UP ? 1 : -1) * SymJ.PI / 2])
    end
    isempty(u.args) && return u
    SymJ._rw_parts(a -> _shift_trig(a, x, table), u)
end
# RUBI's cases for a power of one trig function in a sum, (d trig)^m (a + b (c trig)^n)^p:
# a power of cos, cot or csc there is shifted up by π/2 with everything else (to sin, tan,
# sec: the 4.1.9, 4.3.7 and 4.5.7 rules are written for those); a power of sin, tan or sec
# is left as it is. Returns nothing when the sums are not of that form.
_istrigfn(u) = u isa Sym && u.kind == SymJ.FN && u.name in _TRIG && length(u.args) == 1
function _sum_trig_powers!(out, u, x, insum = false)
    u isa Sym || return out
    insum |= u.kind == SymJ.ADD && has(u, x)
    if u.kind == SymJ.MUL
        for (a, e) in zip(u.args, u.exps)
            if _istrigfn(a)
                insum && push!(out, (a.name, !isone(e)))
                foreach(b -> _sum_trig_powers!(out, b, x, insum), a.args)
            else
                _sum_trig_powers!(out, a, x, insum)
            end
            _sum_trig_powers!(out, e, x, insum)
        end
    elseif u.kind == SymJ.POW && _istrigfn(u.args[1])
        insum && push!(out, (u.args[1].name, !isone(u.args[2])))
        foreach(b -> _sum_trig_powers!(out, b, x, insum), u.args[1].args)
        _sum_trig_powers!(out, u.args[2], x, insum)
    else
        _istrigfn(u) && insum && push!(out, (u.name, false))
        foreach(a -> _sum_trig_powers!(out, a, x, insum), u.args)
        foreach(a -> _sum_trig_powers!(out, a, x, insum), u.exps)
    end
    out
end
function _unify_powers(u, x)
    ps = _sum_trig_powers!(Set{Tuple{Symbol,Bool}}(), u, x)
    (length(ps) == 1 && only(ps)[2]) || return nothing
    length(unique(_trig_args!(Sym[], u))) == 1 || return nothing
    F = only(ps)[1]
    # (d csc)^m (a + b csc^2) is left, (d sec)^m (a + b sec^2) is in csc: 4.5.4.1 has the
    # rules, in csc. (RUBI excepts n = 2, p = 1 from the shift of csc to sec. With it the
    # sign of -sec[v + π/2] stays under d's root, and the answer is off by the root's sign.)
    F in (:csc, :sec) && _trig_power_by_square(u, x, F) && return F === :csc ? u : _shift_cos(u, x)
    F in (:cos, :cot, :csc) ? _shift_trig(u, x, _SHIFT_UP) : u
end
# u = c (d F[v])^m (a + b F[v]^2), with a, b, c, d, m free of x (SymJ may split the power,
# (d F[v])^(3/2) = d F[v] sqrt(d F[v]), so any product of powers of F[v] and d F[v] will do)
function _trig_power_by_square(u, x, F)
    u.kind == SymJ.MUL || return false
    powers = squares = 0
    for (a, e) in zip(u.args, u.exps)
        has(e, x) && return false
        has(a, x) || continue
        if a.kind == SymJ.ADD
            ts = [t for t in _terms(a) if has(t, x)]
            (isone(e) && length(ts) == 1) || return false
            tp = _trig_power(FUNCS["NonfreeFactors"](only(ts), x))
            (tp !== nothing && tp[1] === F && isequal(tp[3], Sym(2))) || return false
            squares += 1
        else
            tp = _trig_power(FUNCS["NonfreeFactors"](a, x))
            (tp !== nothing && tp[1] === F && !has(tp[3], x)) || return false
            powers += 1
        end
    end
    powers > 0 && squares == 1
end
function _unify_mixed(u, x, ns)
    length(unique(_trig_args!(Sym[], u))) == 1 || return u          # one argument
    ss = _sum_trig_names!(Set{Symbol}(), u, x)
    (!isempty(ss) && (issubset(ss, (:cos, :sec)) || ss == Set([:cot]))) || return u
    outside = setdiff(ns, ss)
    _shift_trig(u, x, (:sin in outside || :csc in outside) ? _SHIFT_DOWN : _SHIFT_UP)
end

# FixInertTrigFunction, in part (RUBI's DeactivateTrig is UnifyInertTrigFunction of
# FixInertTrigFunction of DeactivateTrigAux): an integer power of a trig function is
# written as a power of the function its neighbours are in, so that the rules for that
# function apply. Int[sqrt(a + a sin(x)) csc(x)] needs sin(x)^-1 for 4.1.2.1 (RUBI's
# 4.7.1 normalization does csc^m only for m not an integer, and leaves integers to this).
# Of RUBI's rules (IntegrationUtilityFunctions.m), in its order: the constant factor out;
# F[v]^m (c G[w])^n alone -> H[v]^-m (c G[w])^n; a factor in the function of a power of
# a sum kept; u F[v]^n w -> G[v]^-n FixInertTrigFunction[u w] with w a power of a sum
# in H; u tan[v]^m (a + b sin[w])^n -> sin[v]^m/cos[v]^m FixInertTrigFunction[u (a + b
# sin[w])^n] (and cot, cos); cot[v]^m (a + b (c sin[w])^p)^n alone -> tan[v]^-m (...)^n
# (and tan with cos).
const _FIX_INERT_PAIRS = [(:csc, :sin, :sin), (:sec, :cos, :cos), (:cot, :tan, :tan), (:tan, :cot, :cot),
    (:cos, :sec, :sec), (:sin, :csc, :csc), (:sec, :sin, :cos), (:csc, :cos, :sin), (:cos, :tan, :sec),
    (:sin, :cot, :csc), (:sin, :sec, :csc), (:cos, :csc, :sec), (:cot, :sin, :tan), (:tan, :cos, :cot),
    (:csc, :tan, :sin), (:sec, :cot, :cos), (:cot, :sec, :tan), (:tan, :csc, :cot)]
const _FIX_INERT_GROUP = [(:sec, :cos, :cos), (:csc, :sin, :sin), (:sec, :cos, :sin), (:csc, :sin, :cos),
    (:cot, :tan, :tan), (:cos, :sec, :tan), (:csc, :sin, :tan), (:tan, :cot, :cot), (:sin, :csc, :cot),
    (:sec, :cos, :cot), (:cos, :sec, :sec), (:cot, :tan, :sec), (:csc, :sin, :sec), (:sin, :csc, :csc),
    (:tan, :cot, :csc), (:sec, :cos, :csc)]
# f = F(v)^n (n free of x; F a trig function): (F, v, n), else nothing
function _trig_power(f::Sym)
    b, n = f.kind == SymJ.POW ? (f.args[1], f.args[2]) : (f, SymJ.ONE)
    (b.kind == SymJ.FN && b.name in _TRIG && length(b.args) == 1) ? (b.name, b.args[1], n) : nothing
end
# PowerOfInertTrigSumQ[w, F, x]: w = (a + b (c F[v])^n)^p, a nonzero unless p is not an
# integer and n is not 1, or (a + b (d F[v])^p + c (d F[v])^q)^n
function _power_of_trig_sum(w::Sym, F::Symbol, x::Sym)
    base, p = w.kind == SymJ.POW ? (w.args[1], w.args[2]) : (w, SymJ.ONE)
    (base.kind == SymJ.ADD && !has(p, x)) || return false
    xs = [t for t in _terms(base) if has(t, x)]
    (1 <= length(xs) <= 2) || return false
    for t in xs
        tp = _trig_power(FUNCS["NonfreeFactors"](t, x))
        (tp !== nothing && tp[1] === F && !has(tp[3], x)) || return false
    end
    true
end
# w = (a + b (c F[v])^p)^n with a, b, c, n, p free of x (one term in x); with lin, also
# a nonzero and p = 1 (RUBI's (a_ + b_. F[w_])^n_.)
function _trig_sum1(w::Sym, F::Symbol, x::Sym; lin = false)
    base, n = w.kind == SymJ.POW ? (w.args[1], w.args[2]) : (w, SymJ.ONE)
    (base.kind == SymJ.ADD && !has(n, x)) || return false
    ts = _terms(base); xs = [t for t in ts if has(t, x)]
    length(xs) == 1 || return false
    tp = _trig_power(FUNCS["NonfreeFactors"](xs[1], x))
    (tp !== nothing && tp[1] === F && !has(tp[3], x)) || return false
    !lin || (length(ts) > 1 && isone(tp[3]))
end
function _fix_inert_trig(u::Sym, x::Sym)
    u.kind == SymJ.MUL || return u
    c = FUNCS["FreeFactors"](u, x)
    isone(c) || return c * _fix_inert_trig(FUNCS["NonfreeFactors"](u, x), x)
    fs = _factors(u)
    if length(fs) == 2
        for (F, G, H) in _FIX_INERT_PAIRS, (i, j) in ((1, 2), (2, 1))
            ti = _trig_power(fs[i]); tj = _trig_power(FUNCS["NonfreeFactors"](fs[j], x))
            (ti !== nothing && ti[1] === F && _isinteger(ti[3]) && tj !== nothing && tj[1] === G) || continue
            return apply_function(H, Sym[ti[2]])^(-ti[3]) * fs[j]
        end
    end
    if length(fs) >= 3      # u tan[v]^m (a + b sin[w])^n, u not 1
        for (k, f) in enumerate(fs)
            tp = _trig_power(f)
            (tp !== nothing && tp[1] in (:tan, :cot) && _isinteger(tp[3])) || continue
            any(j -> j != k && (_trig_sum1(fs[j], :sin, x; lin = true) || _trig_sum1(fs[j], :cos, x; lin = true)),
                eachindex(fs)) || continue
            s, c = sin(tp[2])^tp[3], cos(tp[2])^tp[3]
            rest = prod(fs[i] for i in eachindex(fs) if i != k; init = SymJ.ONE)
            return (tp[1] === :tan ? s / c : c / s) * _fix_inert_trig(rest, x)
        end
    elseif length(fs) == 2  # cot[v]^m (a + b (c sin[w])^p)^n, tan[v]^m (... cos ...)^n
        for (F, G, H) in ((:cot, :sin, :tan), (:tan, :cos, :cot)), (i, j) in ((1, 2), (2, 1))
            ti = _trig_power(fs[i])
            (ti !== nothing && ti[1] === F && _isinteger(ti[3]) && _trig_sum1(fs[j], G, x)) || continue
            return apply_function(H, Sym[ti[2]])^(-ti[3]) * fs[j]
        end
    end
    sums = [(k, f) for (k, f) in enumerate(fs) if _trig_power(f) === nothing]
    insum(k, H) = any(((j, w),) -> j != k && _power_of_trig_sum(w, H, x), sums)
    # a factor in the function of a power of a sum is kept
    for (k, f) in enumerate(fs)
        tp = _trig_power(f)
        tp !== nothing && insum(k, tp[1]) &&
            return f * _fix_inert_trig(prod(fs[i] for i in eachindex(fs) if i != k; init = SymJ.ONE), x)
    end
    for (F, G, H) in _FIX_INERT_GROUP, (k, f) in enumerate(fs)
        tp = _trig_power(f)
        (tp !== nothing && tp[1] === F && _isinteger(tp[3]) && insum(k, H)) || continue
        rest = prod(fs[i] for i in eachindex(fs) if i != k; init = SymJ.ONE)
        return apply_function(G, Sym[tp[2]])^(-tp[3]) * _fix_inert_trig(rest, x)
    end
    u
end

FUNCS["DeactivateTrig"] = (u, x = X) -> _unify_inert_trig(_fix_inert_trig(_deactivate_trig(_s(u), _s(x)), _s(x)), _s(x))
# (ours: the rule from 4.1.0.1 applies only when it changes the integrand; RUBI's
# active and inert trig functions are the same functions here)
FUNCS["DeactivateChangesQ"] = (u, x) -> !isequal(FUNCS["DeactivateTrig"](u, x), _s(u))

# results: trig functions of v + π/2 back to those of v
const _UNSHIFT = Dict(:sin => (:cos, 1), :cos => (:sin, -1), :tan => (:cot, -1), :cot => (:tan, -1),
    :sec => (:csc, -1), :csc => (:sec, 1))
function _unshift(u)
    u isa Sym || return u
    if u.kind == SymJ.FN && haskey(_UNSHIFT, u.name) && length(u.args) == 1
        w = expand(u.args[1] - SymJ.PI / 2)
        if !has(w, SymJ.PI)
            g, c = _UNSHIFT[u.name]
            return Sym(c) * apply_function(g, Sym[_unshift(w)])
        end
    end
    isempty(u.args) && return u
    SymJ._rw_parts(_unshift, u)
end

# a trig function of an imaginary argument back as a hyperbolic one: g(i w) = c * f(w)
const _TRIG_TO_HYP = Dict(:sin => (:sinh, im), :cos => (:cosh, 1), :tan => (:tanh, im),
    :cot => (:coth, -im), :sec => (:sech, 1), :csc => (:csch, -im),
    # and inverse functions: atanh(i w) = i atan(w), atan(i w) = i atanh(w)
    :atanh => (:atan, im), :atan => (:atanh, im))
function _activate_hyperbolic(u)
    u isa Sym || return u
    if u.kind == SymJ.FN && haskey(_TRIG_TO_HYP, u.name) && length(u.args) == 1
        w = expand(u.args[1] / Sym(im))
        if !has(w, Sym(im)) && !_has_imaginary(w)
            f, c = _TRIG_TO_HYP[u.name]
            return Sym(c) * apply_function(f, Sym[w])
        end
    end
    isempty(u.args) && return u
    SymJ._rw_parts(_activate_hyperbolic, u)
end
# (SymJ's i is (-1)^(1/2), a power; a float complex number is a number)
_has_imaginary(e::Sym) = has(e, Sym(im)) || (e.kind == SymJ.NUMBER && !iszero(imag(e.num))) ||
    ((e.kind == SymJ.ADD || e.kind == SymJ.MUL) && !iszero(imag(e.num))) ||
    any(_has_imaginary, e.args) || any(_has_imaginary, e.exps)
# ActivateTrig stays as in utilities.jl, the identity: rules apply it to a part of their
# result only (4.3.7 #15: ActivateTrig[u] (b tan^n)^p ...), so shifting back there would
# leave tan(v + π/2) and cot(v) side by side; _tidy_result shifts the answer back.

# FunctionOfTrig[u, v, x]: the common linear argument (up to a rational factor) of the
# trig and hyperbolic functions in u, :null when there are none, false when x appears
# outside them or the arguments are not commensurate
function _function_of_trig(u, v, x)
    u isa Sym || return v
    isempty(u.args) && return isequal(u, x) ? false : v
    if u.kind == SymJ.FN && length(u.args) == 1 && (u.name in _TRIG || u.name in _HYPERBOLIC) && _linear_in(u.args[1], x)
        w = u.name in _TRIG ? u.args[1] : Sym(im) * u.args[1]
        v === :null && return w
        C = FUNCS["Coefficient"]
        a, b, c, d = C(v, x, Sym(0)), C(v, x, Sym(1)), C(w, x, Sym(0)), C(w, x, Sym(1))
        q = b / d
        (_eq(a * d - b * c, 0) && _isrational(q)) || return false
        n = Sym(numerator(_rat(q)))
        return a / n + b * x / n
    end
    u.kind == SymJ.FN && u.name in (:Int, :Derivative) && return false
    w = v
    for a in Iterators.flatten((u.args, u.exps))
        w = _function_of_trig(a, w, x)
        w === false && return false
    end
    w
end

# AlgebraicTrigFunctionQ[u, x]: u is built with +, * and powers free of x from constants,
# x, and trig and hyperbolic functions of linear functions of x
function _algebraic_trig(u, x)
    u isa Sym || return true
    has(u, x) || return true
    k = u.kind
    k == SymJ.SYMBOL && return true
    if k == SymJ.FN
        return length(u.args) == 1 && (u.name in _TRIG || u.name in _HYPERBOLIC) && _linear_in(u.args[1], x)
    end
    k == SymJ.POW && return !has(u.args[2], x) && _algebraic_trig(u.args[1], x)
    all(e -> !has(e, x), u.exps) && all(a -> _algebraic_trig(a, x), u.args)
end

const _FOTL = Ref{Any}(nothing)
function _fotl_pattern()
    _FOTL[] === nothing || return _FOTL[]
    trig = Any["trig_", Any["Add", "e.", Any["Multiply", "f.", "x_"]]]
    p = Any["Multiply", Any["Power", Any["Add", "c.", Any["Multiply", "d.", "x_"]], "m."],
        Any["Power", Any["Add", "a.", Any["Multiply", "b.", trig]], "n."]]
    _FOTL[] = SymJ.pattern(pat(p))
end

function _function_of_trig_of_linear(u, x)
    u = _s(u)
    for m in eachmatch(_fotl_pattern(), u)
        n = _fname(m[:trig])
        (n in _TRIG || n in _HYPERBOLIC) || continue
        all(k -> k === :trig || !has(_s(m[k]), x), keys(m)) && return true
    end
    w = _function_of_trig(u, :null, x)
    w !== :null && w !== false && _algebraic_trig(u, x)
end
FUNCS["FunctionOfTrigOfLinearQ"] = (u, x) -> _function_of_trig_of_linear(_s(u), _s(x))
# FunctionOfTrig[u, v, x], and FunctionOfTrig[u, x]: the v of u's trig functions, False
# when u has none (the form 4.7.5's general substitutions use)
FUNCS["FunctionOfTrig"] = function (u, v, x = nothing)
    x === nothing && return (w = _function_of_trig(_s(u), :null, _s(v)); w === :null ? false : w)
    w = _function_of_trig(_s(u), v === nothing ? :null : v, _s(x))
    w === :null ? nothing : w
end

# (ours: the rule from 4.1.0.1 changes nothing here unless u has a hyperbolic function)
_has_hyperbolic(u) = u isa Sym && ((u.kind == SymJ.FN && u.name in _HYPERBOLIC) ||
    any(_has_hyperbolic, u.args) || any(_has_hyperbolic, u.exps))
FUNCS["HasHyperbolicQ"] = u -> _has_hyperbolic(_s(u))

# Mathematica writes an integer negative power of a trig or hyperbolic function as a
# power of its reciprocal (1/Sin[x] is Csc[x]); SymJ keeps sin(x)^-1. Our trig functions
# are both RUBI's active and inert ones, and integrands do better left as they are (RUBI's
# inert-trig rules take cos^2/sin^3; with csc^3 it went to the active-trig rules of 4.7.9,
# many of which OSR does not have). _mma_trig is not applied to integrands for now; the
# reciprocal table is used for hyperbolic powers in _deactivate_trig.
const _RECIP = Dict(:sin => :csc, :cos => :sec, :tan => :cot, :cot => :tan, :sec => :cos, :csc => :sin,
    :sinh => :csch, :cosh => :sech, :tanh => :coth, :coth => :tanh, :sech => :cosh, :csch => :sinh)
function _mma_trig(u)
    u isa Sym || return u
    isempty(u.args) && return u
    if u.kind == SymJ.POW
        b, e = u.args
        if b.kind == SymJ.FN && haskey(_RECIP, b.name) && length(b.args) == 1 && _isinteger(e) && _rat(e) < 0
            return apply_function(_RECIP[b.name], Sym[_mma_trig(b.args[1])])^(-e)
        end
    elseif u.kind == SymJ.MUL
        any(i -> (b = u.args[i]; b.kind == SymJ.FN && haskey(_RECIP, b.name) && _isinteger(u.exps[i]) && _rat(u.exps[i]) < 0), eachindex(u.args)) ||
            return SymJ._rw_parts(_mma_trig, u)
        fs = [_mma_trig(b^e) for (b, e) in zip(u.args, u.exps)]
        return Sym(u.num) * prod(fs)
    end
    SymJ._rw_parts(_mma_trig, u)
end
_has_trig_fn(u) = u isa Sym && ((u.kind == SymJ.FN && haskey(_RECIP, u.name)) || any(_has_trig_fn, u.args) || any(_has_trig_fn, u.exps))
FUNCS["HasTrigQ"] = u -> _has_trig_fn(_s(u))

# TrigToExp[u]: trig and hyperbolic functions as exponentials; ExpandTrigToExp[u, v, x]:
# u times that of v, expanded (RUBI uses it where F^(c (a + b x)) sinh(d + e x)^n has
# e^2 = b^2 c^2 log(F)^2, so that exponentials cancel: e^x sinh(x) = (e^(2x) - 1)/2)
const _EULER = SymJ.E
function _trig_to_exp(u)
    u isa Sym || return u
    isempty(u.args) && return u
    if u.kind == SymJ.FN && length(u.args) == 1
        z = _trig_to_exp(u.args[1])
        ep, em = _EULER^z, _EULER^(-z)
        I = Sym(im); jp, jm = _EULER^(I * z), _EULER^(-I * z)
        n = u.name
        n === :sinh && return (ep - em) / 2
        n === :cosh && return (ep + em) / 2
        n === :tanh && return (ep - em) / (ep + em)
        n === :coth && return (ep + em) / (ep - em)
        n === :sech && return 2 / (ep + em)
        n === :csch && return 2 / (ep - em)
        n === :sin && return (jp - jm) / (2I)
        n === :cos && return (jp + jm) / 2
        n === :tan && return (jp - jm) / (I * (jp + jm))
        n === :cot && return I * (jp + jm) / (jp - jm)
        n === :sec && return 2 / (jp + jm)
        n === :csc && return 2I / (jp - jm)
    end
    SymJ._rw_parts(_trig_to_exp, u)
end
FUNCS["TrigToExp"] = u -> _trig_to_exp(_s(u))
# RUBI's ExpandTrigToExp[u, v, x] is ExpandIntegrand of SimplifyIntegrand[u w] for each
# term w of TrigToExp[v]. Mathematica's simplification writes a power of a sum of
# exponentials as an exponential times a power of a polynomial in one exponential,
# (e^(ix) - e^(-ix))^-4 = e^(4ix) (e^(2ix) - 1)^-4, and Mathematica's Expand leaves
# denominators as they are (SymJ.expand_numer; expand multiplies them out), so 5.6.2 #41's
# e^x csc(x)^3 cot(x) gives 8 e^((1+3i)x)/(e^(2ix) - 1)^4 + 8 e^((1+5i)x)/(e^(2ix) - 1)^4,
# which 2.3's rules take, and not the same over e^(8ix) - 4e^(6ix) + ... + 1
FUNCS["ExpandTrigToExp"] = function (args...)
    u, v, x = length(args) == 2 ? (SymJ.ONE, _s(args[1]), _s(args[2])) : (_s(args[1]), _s(args[2]), _s(args[3]))
    w = _trig_to_exp(v)
    sum((SymJ.expand_numer(_exp_sum_powers(u * t, x)) for t in _terms(w)); init = SymJ.ZERO)
end
# u with each power of a sum of exponentials e^(k_j x) (k_j rational multiples of one k)
# written e^(m k x) times a power of a polynomial in e^(k x) (m the least multiple, k
# with a positive coefficient where PosQ decides)
function _exp_sum_powers(u::Sym, x::Sym)
    u = _s(u)
    u.kind == SymJ.MUL || u.kind == SymJ.POW || return u
    fs = u.kind == SymJ.MUL ? collect(zip(u.args, u.exps)) : [(u.args[1], u.args[2])]
    changed = false
    out = Sym[]
    for (b, e) in fs
        r = (b.kind == SymJ.ADD && _isinteger(e)) ? _exp_poly(b, x) : nothing
        if r === nothing
            push!(out, b^e)
        else
            changed = true
            push!(out, SymJ.exp(r[1] * e) * r[2]^e)
        end
    end
    changed || return u
    _s((u.kind == SymJ.MUL ? Sym(u.num) : SymJ.ONE) * prod(out))
end
# b = e^m p, p a sum of c_j e^(n_j k x) with integers n_j >= 0 (one of them 0): (m, p)
function _exp_poly(b::Sym, x::Sym)
    ts = _terms(b)
    cs = Sym[]                                  # the coefficient of x in each exponent
    for t in ts
        has(t, x) || (push!(cs, SymJ.ZERO); continue)
        ks = [w for (f, w) in _pow_factors(t) if f === SymJ.E && has(w, x)]
        (length(ks) == 1 && FUNCS["LinearQ"](ks[1], x)) || return nothing
        any(f -> f !== SymJ.E && has(f, x), first.(_pow_factors(t))) && return nothing
        push!(cs, FUNCS["Coefficient"](ks[1], x, SymJ.ONE))
    end
    nz = [c for c in cs if !iszero(c)]
    length(nz) >= 1 || return nothing
    k = nz[1]
    rs = [_s(c / k) for c in cs]
    all(_isrational, rs) || return nothing
    q = reduce(lcm, (denominator(_rat(r)) for r in rs); init = 1)
    k = k / q
    ns = [Int(_rat(r) * q) for r in rs]
    FUNCS["PosQ"](k) || (k = -k; ns = -ns)
    lo = minimum(ns)
    (lo < 0 && maximum(ns) > lo) || return nothing    # already a polynomial in e^(k x)
    p = sum((_s(t * SymJ.exp(-lo * k * x)) for t in ts); init = SymJ.ZERO)
    (lo * k * x, _s(p))
end
_pow_factors(t::Sym) = t.kind == SymJ.MUL ? collect(zip(t.args, t.exps)) :
    t.kind == SymJ.POW ? [(t.args[1], t.args[2])] : [(t, SymJ.ONE)]

# ---- functions of exponentials: FunctionOfExponentialQ, FunctionOfExponential,
# FunctionOfExponentialFunction (after IntegrationUtilityFunctions.m). u is a function
# of F^v, v linear in x, when x appears only in exponentials F^(a + b x) (and hyperbolic
# functions of linear arguments, as exponentials) whose exponents are rational multiples
# of one another. Then v = F^(b x/D) for one of them, and each exponential is a constant
# times a power of v. (RUBI keeps the constant term of v in some cases; v here has none,
# which is the same substitution up to a constant factor.)

# the exponentials of u: (base, exponent) pairs, `false` when x appears elsewhere;
# `flag` is set when there is an explicit exponential
function _foe_collect!(acc, u, x, flag::Ref{Bool})
    u isa Sym || return true
    has(u, x) || return true
    isequal(u, x) && return false
    k = u.kind
    if k == SymJ.FN
        u.name in (:Int, :Derivative) && return false
        if u.name in _HYPERBOLIC && length(u.args) == 1 && _linear_in(u.args[1], x)
            push!(acc, (SymJ.E, u.args[1])); return true
        end
        return all(a -> _foe_collect!(acc, a, x, flag), u.args)
    elseif k == SymJ.POW
        b, e = u.args
        has(b, x) || return _foe_collect_power!(acc, b, e, x, flag)
        has(e, x) && return false
        return _foe_collect!(acc, b, x, flag)
    elseif k == SymJ.MUL
        for (b, e) in zip(u.args, u.exps)
            if !has(b, x) && has(e, x)
                _foe_collect_power!(acc, b, e, x, flag) || return false
            else
                has(e, x) && return false
                _foe_collect!(acc, b, x, flag) || return false
            end
        end
        return true
    end
    all(a -> _foe_collect!(acc, a, x, flag), u.args)
end

# B^e, B free of x: RUBI's test splits a sum e into a product of powers, and looks into an
# exponent that is not linear, so E^(x + E^x) is E^x E^(E^x), a function of E^x
function _foe_collect_power!(acc, B, e, x, flag)
    for t in (_linear_in(e, x) ? [e] : _terms(e))
        if _linear_in(t, x)
            flag[] = true; push!(acc, (B, t))
        else
            _foe_collect!(acc, t, x, flag) || return false
        end
    end
    true
end

# the substitution: (base, unit exponent w with v = base^w, D), or nothing
function _foe(u, x)
    acc, flag = Tuple{Sym,Sym}[], Ref(false)
    _foe_collect!(acc, _s(u), x, flag) || return nothing
    (flag[] && !isempty(acc)) || return nothing
    C = FUNCS["Coefficient"]
    B0, w0 = acc[1]
    e1 = C(w0, x, Sym(1))
    D = 1
    for (B, w) in acc
        r = cancel(log(B) * C(w, x, Sym(1)) / (log(B0) * e1))
        _isrational(r) || return nothing
        D = lcm(D, Int(denominator(_rat(r))))
    end
    (B0, e1 * x / D, D)
end

FUNCS["FunctionOfExponentialQ"] = (u, x) -> _foe(_s(u), _s(x)) !== nothing
FUNCS["FunctionOfExponential"] = function (u, x)
    s = _foe(_s(u), _s(x)); s === nothing && throw(OSRError("FunctionOfExponential"))
    s[1]^s[2]
end

# u with each exponential written as a constant times a power of x (the new variable)
function _foe_replace(u, x, B0, w)
    u isa Sym || return u
    has(u, x) || return u
    C = FUNCS["Coefficient"]
    unit = log(B0) * C(w, x, Sym(1))                  # log of v per unit of x
    pw1(B, e) = B^C(e, x, Sym(0)) * x^cancel(log(B) * C(e, x, Sym(1)) / unit)
    pw(B, e) = _linear_in(e, x) ? pw1(B, e) :
        prod(_linear_in(t, x) ? pw1(B, t) : B^_foe_replace(t, x, B0, w) for t in _terms(e); init = SymJ.ONE)
    k = u.kind
    if k == SymJ.FN && u.name in _HYPERBOLIC && length(u.args) == 1 && _linear_in(u.args[1], x)
        return _foe_replace(_trig_to_exp(u), x, B0, w)
    elseif k == SymJ.POW && !has(u.args[1], x)
        return pw(u.args[1], u.args[2])
    elseif k == SymJ.MUL
        return Sym(u.num) * prod((!has(b, x) && has(e, x)) ? pw(b, e) : _foe_replace(b, x, B0, w)^e
                                 for (b, e) in zip(u.args, u.exps); init = SymJ.ONE)
    end
    SymJ._rw_parts(a -> _foe_replace(a, x, B0, w), u)
end
FUNCS["FunctionOfExponentialFunction"] = function (u, x)
    x = _s(x); s = _foe(_s(u), x); s === nothing && throw(OSRError("FunctionOfExponentialFunction"))
    _simplify_integrand(_foe_replace(_s(u), x, s[1], s[2]))
end

FUNCS["D"] = (u, x) -> diff(_s(u), _s(x))

# (ours: the two exclusions of RUBI's rule, Not[MatchQ[u, w_*(a_.*v_^n_)^m_ /; FreeQ[{a,
# m, n}, x] && IntegerQ[m*n]]] and Not[MatchQ[u, E^(c_.*(a_. + b_.*x))*F_[v_] /;
# InverseFunctionQ[F[x]]]]: a power of a power with an integer total exponent, and an
# exponential times an inverse function, are left to other rules)
function _foe_excluded(u, x)
    for f in _factors(u)
        f.kind == SymJ.POW && f.args[1].kind == SymJ.MUL && _isinteger(f.args[2]) &&
            any(e -> !_isinteger(e) && _isinteger(e * f.args[2]), f.args[1].exps) && return true
        f.kind == SymJ.FN && f.name in _INVERSE && return true
    end
    false
end
FUNCS["FunctionOfExponentialExcludedQ"] = (u, x) -> _foe_excluded(_s(u), _s(x))

# ---- SubstFor[v, u, x]: u as a function of v, with x standing for v; FunctionOfQ[v, u,
# x]: u is a function of v (after IntegrationUtilityFunctions.m; for a trig or hyperbolic
# v see trigsubst.jl)

const _T = Sym(:𝓉)          # the new variable while substituting

# SubstForAux[u, v, x]: occurrences of v, and of powers of v's base, as powers of _T
function _subst_for_aux(u::Sym, v::Sym, x::Sym)
    isequal(u, v) && return _T
    if isempty(u.args)
        v.kind == SymJ.POW && !has(v.args[2], x) && isequal(u, v.args[1]) && return _T^(1 / v.args[2])
        return u
    end
    if u.kind == SymJ.POW && !has(u.args[2], x)
        b, e = u.args
        isequal(b, v) && return _T^e
        v.kind == SymJ.POW && !has(v.args[2], x) && isequal(b, v.args[1]) && return _T^cancel(e / v.args[2])
        return _subst_for_aux(b, v, x)^e
    end
    if u.kind == SymJ.MUL
        c = FUNCS["FreeFactors"](u, x)
        isone(c) || return c * _subst_for_aux(FUNCS["NonfreeFactors"](u, x), v, x)
        return prod((_subst_for_aux(isone(e) ? b : b^e, v, x) for (b, e) in zip(u.args, u.exps)); init = SymJ.ONE)
    end
    SymJ._rw_parts(a -> _subst_for_aux(a, v, x), u)
end

# u in terms of v, as an expression in _T; nothing when x is left
function _subst_for(v, u, x)
    v, u, x = _s(v), _s(u), _s(x)
    isempty(v.args) && return subs(u, v => _T)                  # an atom
    c = FUNCS["FreeFactors"](v, x)
    if v.kind == SymJ.MUL && !isone(c)                         # SubstFor[w, u, x/c] with v = c w
        w = _subst_for(FUNCS["NonfreeFactors"](v, x), u, x)
        return w === nothing ? nothing : subs(w, _T => _T / c)
    end
    v.kind == SymJ.FN && (v.name in _TRIG || v.name in _HYPERBOLIC) && length(v.args) == 1 &&
        return _subst_for_trigv(v, u, x)
    if _linear_in(v, x)                                         # x = (t - a)/b, exactly
        a, b = FUNCS["Coefficient"](v, x, Sym(0)), FUNCS["Coefficient"](v, x, Sym(1))
        return subs(u, x => (_T - a) / b)
    end
    w = _subst_for_aux(u, v, x)
    has(w, x) ? nothing : w
end

FUNCS["SubstFor"] = function (args...)
    w = length(args) == 4 ? _s(args[1]) : SymJ.ONE
    v, u, x = length(args) == 4 ? args[2:4] : args
    r = _subst_for(v, u, x)
    r === nothing && throw(OSRError("SubstFor: not a function of $v"))
    r = _simplify_integrand(w * subs(r, _T => _s(x)))
    vs = _s(v)
    vs.kind == SymJ.FN && (vs.name in _TRIG || vs.name in _HYPERBOLIC) ? _factored(r) : r
end

# A rational function as RUBI's SimplifyIntegrand leaves the result of a trig or
# hyperbolic substitution: factored. Our cancel multiplies out the denominator, and a denominator such as
# (a + b x)(1 + x^2) multiplied out sends the cubic rules of 1.1.3 to Cardano's roots
# instead of partial fractions (4.3.4.2 #28 did not finish).
function _factored(r::Sym)
    _is_ratexpr(r) || return r
    f = try factor(r) catch err; err isa InterruptException && rethrow(); r end
    f isa Sym ? f : r
end

# FunctionOfExpnQ[u, v, x]: u is a function of v (v not a trig or hyperbolic function):
# the degree, as a rational, or false. Powers of v's base must be integer multiples of
# v's power.
function _function_of_expn(u::Sym, v::Sym, x::Sym)
    isequal(u, v) && return 1 // 1
    isempty(u.args) && return isequal(u, x) ? false : 0 // 1
    u.kind == SymJ.FN && u.name in (:Int, :Derivative) && return false
    if u.kind == SymJ.POW && !has(u.args[2], x)
        b, e = u.args
        isequal(b, v) && return _isinteger(e) ? _rat(e) : 1 // 1
        if v.kind == SymJ.POW && !has(v.args[2], x) && isequal(b, v.args[1])
            ve = v.args[2]
            if _isrational(ve)
                (_isrational(e) && isinteger(_rat(e) / _rat(ve)) && (_rat(ve) > 0 || _rat(e) < 0)) || return false
                return _rat(e) / _rat(ve)
            end
            q = cancel(e / ve)
            return _isinteger(q) ? _rat(q) : false
        end
        return _function_of_expn(b, v, x)
    end
    if u.kind == SymJ.MUL
        c = FUNCS["FreeFactors"](u, x)
        isone(c) || return _function_of_expn(FUNCS["NonfreeFactors"](u, x), v, x)
        parts = [isone(e) ? b : b^e for (b, e) in zip(u.args, u.exps)]
    elseif u.kind == SymJ.ADD
        parts = _terms(u)
    else
        parts = u.args
    end
    g = 0 // 1
    for p in parts
        d = _function_of_expn(p, v, x)
        d === false && return false
        g = gcd(g, d)
    end
    g
end

FUNCS["FunctionOfQ"] = function (v, u, x, pure = false)
    v, u, x = _s(v), _s(u), _s(x)
    has(u, x) || return false
    isempty(v.args) && return true
    c = FUNCS["FreeFactors"](v, x)
    v.kind == SymJ.MUL && !isone(c) && (v = FUNCS["NonfreeFactors"](v, x))
    v.kind == SymJ.FN && (v.name in _TRIG || v.name in _HYPERBOLIC) && length(v.args) == 1 &&
        return _function_of_trigq(v, u, x, pure === true)
    _function_of_expn(u, v, x) !== false
end
FUNCS["FunctionOfExpnQ"] = (u, v, x) -> (d = _function_of_expn(_s(u), _s(v), _s(x)); d === false ? false : Sym(d))

# ---- more of RUBI's algebraic predicates and normalizations (IntegrationUtilityFunctions.m).
# (PowerOfLinearQ, PowerOfLinearMatchQ and NormalizePowerOfLinear, used by four rules, are
# not defined in RUBI 4.16.1: in Mathematica the conditions stay unevaluated and the rules
# never apply, so they are left unsupported here, which comes to the same.)

_Rt(u, n) = FUNCS["Rt"](_s(u), Sym(n))

# FractionalPowerFactorQ[u]: u has a factor with a fractional power (or is complex)
function _fractional_power_factor(u)
    u isa Sym || return false
    u.kind == SymJ.NUMBER && return !iszero(imag(u.num))
    u.kind == SymJ.POW && return _isrational(u.args[2]) && !_isinteger(u.args[2])
    u.kind == SymJ.MUL && return any(e -> _isrational(e) && !_isinteger(e), u.exps) || any(_fractional_power_factor, u.args)
    false
end
FUNCS["FractionalPowerFactorQ"] = u -> _fractional_power_factor(_s(u))
FUNCS["NiceSqrtQ"] = u -> (u = _s(u); _isrational(u) ? _rat(u) > 0 : !_fractional_power_factor(_Rt(u, 2)))

# SimplerSqrtQ[u, v]: Sqrt[u] is simpler than Sqrt[v]
function _simpler_sqrt(u, v)
    lt(a) = FUNCS["LtQ"](a, Sym(0))
    lt(v) && !lt(u) && return true
    lt(u) && !lt(v) && return false
    su, sv = _Rt(u, 2), _Rt(v, 2)
    if _isinteger(su)
        return _isinteger(sv) ? _rat(su) < _rat(sv) : true
    end
    _isinteger(sv) && return false
    if _isrational(su)
        return _isrational(sv) ? _rat(su) < _rat(sv) : true
    end
    _isrational(sv) && return false
    P = FUNCS["PosQ"]
    if P(u)
        return P(v) ? leafcount(su) < leafcount(sv) : true
    end
    P(v) && return false
    leafcount(su) < leafcount(sv) && return true
    leafcount(sv) < leafcount(su) && return false
    string(u) < string(v)          # (Not[OrderedQ[{v, u}]]: an order of expressions, approximate)
end
FUNCS["SimplerSqrtQ"] = (u, v) -> _simpler_sqrt(_s(u), _s(v))

# AlgebraicFunctionQ[u, x, flag]: built from x with +, * and rational powers (any power
# free of x with flag)
function _algebraic_function(u, x, flag)
    u isa Sym || (u isa AbstractVector && return all(a -> _algebraic_function(a, x, flag), u)) || return true
    (isempty(u.args) || !has(u, x)) && return true
    if u.kind == SymJ.POW
        e = u.args[2]
        return (_isrational(e) || (flag && !has(e, x))) && _algebraic_function(u.args[1], x, flag)
    end
    if u.kind == SymJ.MUL
        return all(e -> _isrational(e) || (flag && !has(e, x)), u.exps) && all(a -> _algebraic_function(a, x, flag), u.args)
    end
    u.kind == SymJ.ADD && return all(a -> _algebraic_function(a, x, flag), u.args)
    false
end
FUNCS["AlgebraicFunctionQ"] = (u, x, flag = false) -> _algebraic_function(u isa AbstractVector ? u : _s(u), _s(x), flag === true)

FUNCS["BinomialDegree"] = (u, x) -> (p = _binomial_parts(_s(u), _s(x)); p === nothing ? throw(OSRError("BinomialDegree")) : p[3])

# TrinomialParts[u, x]: (a, b, c, n) with u = a + b x^n + c x^(2n), or nothing
function _trinomial_parts(u::Sym, x::Sym)
    cs = FUNCS["PolyQ"](u, x) ? _coeffs(u, x) : nothing
    if cs !== nothing
        L = length(cs)
        (L < 3 || iseven(L) || _eq(cs[(L+1)÷2], 0)) && return nothing
        all(i -> i in (1, (L+1)÷2, L) || _eq(cs[i], 0), 1:L) || return nothing
        return (cs[1], cs[(L+1)÷2], cs[L], Sym((L - 1) ÷ 2))
    end
    if u.kind == SymJ.POW && _eq(u.args[2], 2)
        p = _binomial_parts(u.args[1], x)
        (p === nothing || _eq(p[1], 0)) && return nothing
        return (p[1]^2, 2p[1] * p[2], p[2]^2, p[3])
    end
    if u.kind == SymJ.MUL
        c = FUNCS["FreeFactors"](u, x)
        if !isone(c)
            t = _trinomial_parts(FUNCS["NonfreeFactors"](u, x), x)
            return t === nothing ? nothing : (c * t[1], c * t[2], c * t[3], t[4])
        end
        fs = _factors(u); length(fs) == 2 || return nothing
        p, q = _binomial_parts(fs[1], x), _binomial_parts(fs[2], x)
        (p === nothing || q === nothing) && return nothing
        (a, b, m), (c2, d, n) = p, q
        (_eq(m, n) && !_eq(a * d + b * c2, 0)) || return nothing
        return (a * c2, a * d + b * c2, b * d, m)
    end
    if u.kind == SymJ.ADD
        f = FUNCS["FreeTerms"](u, x)
        if !iszero(f)
            t = _trinomial_parts(FUNCS["NonfreeTerms"](u, x), x)
            return t === nothing ? nothing : (f + t[1], t[2], t[3], t[4])
        end
        ms = _monomials(u, x)
        ms === nothing && return nothing
        ks = [k for k in keys(ms) if !iszero(k)]
        length(ks) == 2 || return nothing
        n, j = _eq(ks[2], 2ks[1]) ? (ks[1], ks[2]) : _eq(ks[1], 2ks[2]) ? (ks[2], ks[1]) : (nothing, nothing)
        n === nothing && return nothing
        return (get(ms, SymJ.ZERO, SymJ.ZERO), ms[n], ms[j], n)
    end
    nothing
end
FUNCS["TrinomialQ"] = (u, x) -> _each(u) do v
    v = _s(v); x = _s(x)
    _trinomial_parts(v, x) !== nothing && !FUNCS["QuadraticQ"](v, x) &&
        !(v.kind == SymJ.POW && _eq(v.args[2], 2) && _binomial_parts(v.args[1], x) !== nothing)
end
# TrinomialMatchQ[u, x]: a. + b. x^n. + c. x^j. with j = 2 n (syntactic)
FUNCS["TrinomialMatchQ"] = (u, x) -> _each(u) do v
    ms = _monomials(_s(v), _s(x)); ms === nothing && return false
    ks = [k for k in keys(ms) if !iszero(k)]
    length(ks) == 2 && (_eq(ks[2], 2ks[1]) || _eq(ks[1], 2ks[2]))
end

# GeneralizedBinomialParts[u, x]: (a, b, n, q) with u = a x^q + b x^n, n - q > 0
# (every term has a power of x: a x^q + b x^n, unlike a binomial, has no constant term)
function _gen_binomial_parts(u::Sym, x::Sym)
    ms = _monomials(u, x)
    if ms !== nothing && length(ms) == 2 && !any(iszero, keys(ms))
        (q, a), (n, b) = collect(ms)
        if !FUNCS["PosQ"](n - q)
            q, a, n, b = n, b, q, a
        end
        FUNCS["PosQ"](n - q) && return (a, b, n, q)
    end
    if u.kind == SymJ.MUL
        c = FUNCS["FreeFactors"](u, x)
        if !isone(c)
            t = _gen_binomial_parts(FUNCS["NonfreeFactors"](u, x), x)
            return t === nothing ? nothing : (c * t[1], c * t[2], t[3], t[4])
        end
        for (i, f) in enumerate(_factors(u))
            m = _monomial(f, x); (m === nothing || !isone(m[1])) && continue
            rest = prod(g for (j, g) in enumerate(_factors(u)) if j != i; init = SymJ.ONE)
            t = _gen_binomial_parts(rest, x)
            t !== nothing && !_eq(m[2] + t[3], 0) && !_eq(m[2] + t[4], 0) && return (t[1], t[2], m[2] + t[3], m[2] + t[4])
            p = _binomial_parts(rest, x)
            p !== nothing && !_eq(m[2] + p[3], 0) && return (p[1], p[2], m[2] + p[3], m[2])
        end
    end
    nothing
end
FUNCS["GeneralizedBinomialQ"] = (u, x) -> _each(v -> _gen_binomial_parts(_s(v), _s(x)) !== nothing, u)
FUNCS["GeneralizedBinomialMatchQ"] = (u, x) -> _each(u) do v
    ms = _monomials(_s(v), _s(x)); ms !== nothing && length(ms) == 2 && !any(iszero, keys(ms))
end

# GeneralizedTrinomialParts[u, x]: (a, b, c, n, q) with u = a x^q + b x^n + c x^(2n - q)
function _gen_trinomial_parts(u::Sym, x::Sym)
    ms = _monomials(u, x)
    # a polynomial not written as a sum of monomials, such as 1 - (1 - x^2)^3: RUBI reads
    # its exponents from the expanded form (GeneralizedTrinomialMatchQ stays literal, so
    # 1.4.2 #26 then rewrites u^p as ExpandToSum[u, x]^p)
    if ms === nothing && u.kind != SymJ.MUL && FUNCS["PolyQ"](u, x)
        ms = _monomials(expand(u), x)
    end
    if ms !== nothing && length(ms) == 3 && !any(iszero, keys(ms))
        ks = collect(keys(ms))
        for q in ks, n in ks, r in ks
            length(unique([q, n, r])) == 3 || continue
            _eq(r, 2n - q) || continue
            # (the term with exponent q first: RUBI's pattern a x^q + b x^n + c x^r)
            FUNCS["PosQ"](n - q) || continue
            return (ms[q], ms[n], ms[r], n, q)
        end
    end
    if u.kind == SymJ.MUL
        c = FUNCS["FreeFactors"](u, x)
        if !isone(c)
            t = _gen_trinomial_parts(FUNCS["NonfreeFactors"](u, x), x)
            return t === nothing ? nothing : (c * t[1], c * t[2], c * t[3], t[4], t[5])
        end
        for (i, f) in enumerate(_factors(u))
            m = _monomial(f, x); (m === nothing || !isone(m[1])) && continue
            rest = prod(g for (j, g) in enumerate(_factors(u)) if j != i; init = SymJ.ONE)
            t = _gen_trinomial_parts(rest, x)
            t !== nothing && !_eq(m[2] + t[4], 0) && !_eq(m[2] + t[5], 0) && return (t[1], t[2], t[3], m[2] + t[4], m[2] + t[5])
            p = _trinomial_parts(rest, x)
            p !== nothing && !_eq(m[2] + p[4], 0) && return (p[1], p[2], p[3], m[2] + p[4], m[2])
        end
    end
    nothing
end
FUNCS["GeneralizedTrinomialQ"] = (u, x) -> _each(v -> _gen_trinomial_parts(_s(v), _s(x)) !== nothing, u)
FUNCS["GeneralizedTrinomialMatchQ"] = (u, x) -> _each(u) do v
    ms = _monomials(_s(v), _s(x)); ms === nothing && return false
    (length(ms) == 3 && !any(iszero, keys(ms))) || return false
    ks = collect(keys(ms))
    any(_eq(r, 2n - q) for q in ks, n in ks, r in ks if length(unique([q, n, r])) == 3)
end
FUNCS["GeneralizedTrinomialDegree"] = (u, x) -> (t = _gen_trinomial_parts(_s(u), _s(x));
    t === nothing ? throw(OSRError("GeneralizedTrinomialDegree")) : t[4] - t[5])

# PseudoBinomialParts[u, x]: (a, 1, c, d, n) with u = a + (c + d x)^n, n > 2
function _pseudo_binomial_parts(u::Sym, x::Sym)
    FUNCS["PolyQ"](u, x) || return nothing
    cs = _coeffs(u, x); n = length(cs) - 1
    n > 2 || return nothing
    d = _Rt(cs[n+1], n)
    c = cs[n] / (n * d^(n - 1))
    a = expand(u - (c + d * x)^n)
    (!_eq(a, 0) && !has(a, x)) || return nothing
    (a, SymJ.ONE, c, d, Sym(n))
end
# (u and v must be polynomials of the same degree n > 2 first: the parts take an nth root
# and an expansion, and 1.1.3.3 #54 asks this of every pair of factors of an integrand,
# almost never true: 700 µs a call, 5 s of guards on a 227-problem sample)
FUNCS["PseudoBinomialPairQ"] = function (u, v, x)
    u, v, x = _s(u), _s(v), _s(x)
    cu = _coeffs(u, x); cu === nothing && return false
    cv = _coeffs(v, x); cv === nothing && return false
    (length(cu) == length(cv) && length(cu) > 3) || return false
    p = _pseudo_binomial_parts(u, x); p === nothing && return false
    q = _pseudo_binomial_parts(v, x)
    q !== nothing && all(i -> isequal(p[i], q[i]), 3:5)
end
FUNCS["NormalizePseudoBinomial"] = (u, x) -> (p = _pseudo_binomial_parts(_s(u), _s(x));
    p === nothing ? throw(OSRError("NormalizePseudoBinomial")) : p[1] + p[2] * (p[3] + p[4] * _s(x))^p[5])

# PolynomialDivide[u, v, x]: quotient + remainder/v; [u, v, w, x]: the same in w
function _polynomial_divide(u, v, x)
    q, r = _divrem(u, v, x)
    q + cancel(r) / v
end
FUNCS["PolynomialDivide"] = function (args...)
    length(args) == 3 && return _polynomial_divide(_s(args[1]), _s(args[2]), _s(args[3]))
    u, v, w, x = map(_s, args)
    su, sv = _subst_for(w, u, x), _subst_for(w, v, x)
    (su === nothing || sv === nothing) && throw(OSRError("PolynomialDivide"))
    subs(_polynomial_divide(su, sv, _T), _T => w)
end

# ---- small RUBI and Mathematica utilities that some rules use (the rules were skipped
# without them)

# A literal power (b_. S)^(n/2), n odd and |n| > 1, S = x or a trig function: SymJ keeps
# (b S)^(3/2) as b S sqrt(b S), so the 23 rules with one (1.1.2.2 #19, 4.1.3.1 #29, ...)
# match only for b = 1. Such a rule is loaded a second time for S^t sqrt(b S) (t = 1 for
# 3/2), with b^t, a constant outside the integral, divided out of its result. 4.1.3.1 #30
# gives (-cos(v))^(3/2) for #29 (4.2.3.1 #443, #444, #447, #448). The rule, or nothing.
function _split_power_rule(r)
    found = Ref{Any}(nothing)
    half(e) = e isa AbstractVector && length(e) == 3 && e[1] == "Multiply" && e[2] isa Integer && isodd(e[2]) &&
              abs(e[2]) > 1 && e[3] == Any["Power", 2, -1]
    base(e) = e isa AbstractVector && length(e) == 3 && e[1] == "Multiply" && e[2] isa AbstractString && endswith(e[2], ".")
    function split(e, sgn)
        (e isa AbstractVector && found[] === nothing) || return e
        if length(e) == 3 && e[1] == "Power"
            if half(e[3]) && base(e[2])
                b, S, t = chop(e[2][2]), e[2][3], div(e[3][2], 2)
                found[] = (b, sgn * t)
                return Any["Multiply", t == 1 ? S : Any["Power", S, t],
                    Any["Power", Any["Multiply", b * "_", S], Any["Multiply", sign(t), Any["Power", 2, -1]]]]
            end
            e[3] == -1 && return Any["Power", split(e[2], -sgn), -1]
            return e
        end
        e[1] == "Multiply" || return e
        as = Any["Multiply"]
        for a in e[2:end]
            w = split(a, sgn)
            w !== a && w isa AbstractVector && w[1] == "Multiply" ? append!(as, w[2:end]) : push!(as, w)
        end
        as
    end
    p = r["pattern"]
    (p isa AbstractVector && length(p) == 3 && p[1] == "Int") || return nothing
    q = split(p[2], 1)
    found[] === nothing && return nothing
    b, t = found[]
    merge(Dict{String,Any}(r), Dict{String,Any}("pattern" => Any["Int", q, p[3]],
        "result" => Any["Multiply", Any["Power", b, -t], r["result"]]))
end

# 2.3 #30, F^(a_. + b_. v_) with v a power of a linear function written out: Mathematica
# tries the whole exponent as v (a = 0, b = 1), SymJ's matcher doesn't for a sum. So the
# rule is for F^v_ here, without a and b.
function _whole_exponent(e)
    e isa AbstractVector || return e
    e == Any["Add", "a.", Any["Multiply", "b.", "v_"]] && return "v_"
    e == Any["List", "F", "a", "b"] && return Any["List", "F"]
    length(e) == 3 && e[1:2] == Any["Add", "a"] && e[3] isa AbstractVector && e[3][1:2] == Any["Multiply", "b"] && return e[3][3]
    Any[_whole_exponent(a) for a in e]
end
# only a rule with that pattern: 2.2's for u^m (a + b (F^(g v))^n)^p also uses PowerOfLinearMatchQ,
# and its a + b (...) has to stay
_is_whole_exponent_rule(r) = _has_head(r["constraints"], "PowerOfLinearMatchQ") &&
    _contains(r["pattern"], Any["Power", "F_", Any["Add", "a.", Any["Multiply", "b.", "v_"]]])
_contains(e, s) = e == s || (e isa AbstractVector && any(a -> _contains(a, s), e))
_whole_exponent_rule(r) = !_is_whole_exponent_rule(r) ? r :
    merge(Dict{String,Any}(r), Dict{String,Any}(k => _whole_exponent(r[k]) for k in ("pattern", "constraints", "result")))

# Atan2[x, y]: Mathematica's ArcTan[x, y], the angle of the point (x, y), as 2 ArcTan[y/(
# Sqrt[x^2 + y^2] + x)]: right off the negative x axis (4.1.5, 4.1.6: a cos + b sin =
# Sqrt[a^2 + b^2] cos(v - ArcTan[a, b]))
FUNCS["Atan2"] = (x, y) -> (x = _s(x); y = _s(y); iszero(y) ? (FUNCS["GtQ"](x, 0) === true ? SymJ.ZERO : throw(OSRError("Atan2 on the negative x axis"))) : 2atan(y / (sqrt(x^2 + y^2) + x)))
FUNCS["Factor"] = u -> (u = _s(u); try factor(u) catch err; err isa InterruptException && rethrow(); _timedout(err) && rethrow(); u end)
# Divides[y, u, x]: u/y when it is free of x, else False. RUBI simplifies u/y; here a
# quotient that is numerically not free of x is rejected first, and the rest cancelled
# (SymJ's simplify in every guard made some trig problems 5x slower)
function _divides(y, u, x)
    y, u, x = _s(y), _s(u), _s(x)
    q = u / y
    _free(q, x) && return q
    _numerically_nonfree(q, x) && return false
    q = cancel(q)
    _free(q, x) ? q : false
end
FUNCS["Divides"] = _divides
# PerfectSquareQ[u]: u is the square of a rational number or of a polynomial (its factors
# to even powers)
function _perfect_square(u)
    u = _s(u)
    if _isrational(u)
        r = _rat(u)
        r >= 0 || return false
        n, d = numerator(r), denominator(r)
        return isqrt(n)^2 == n && isqrt(d)^2 == d
    end
    f = try factor(u) catch; return false end
    fs = f.kind == SymJ.MUL ? collect(zip(f.args, f.exps)) : f.kind == SymJ.POW ? [(f.args[1], f.args[2])] : return false
    c = f.kind == SymJ.MUL ? Sym(f.num) : SymJ.ONE
    all(((b, e),) -> _isinteger(e) && iseven(_rat(e)), fs) && _perfect_square(c)
end
FUNCS["PerfectSquareQ"] = _perfect_square
FUNCS["Quotient"] = (m, n) -> (m = _s(m); n = _s(n); _isrational(m) && _isrational(n)) ? Sym(fld(_rat(m), _rat(n))) : throw(OSRError("Quotient"))
FUNCS["Binomial"] = (n, k) -> (n = _s(n); k = _s(k); _isinteger(n) && _isinteger(k)) ? Sym(binomial(BigInt(_rat(n)), BigInt(_rat(k)))) : throw(OSRError("Binomial"))
# (a + b x)! is SymJ's factorial, kept as it is (8.6 #233: RUBI's rule 24 is written with it)
FUNCS["Factorial"] = n -> (n = _s(n); _isinteger(n) && _rat(n) >= 0) ? Sym(factorial(BigInt(_rat(n)))) : factorial(n)
FUNCS["Apart"] = (u, x = X) -> (u = _s(u); try apart(u, _s(x)) catch err; err isa InterruptException && rethrow(); _timedout(err) && rethrow(); u end)
# ExpandExpression[u, x], RationalFunctionExpand[u, x]: our ExpandIntegrand[u, x] (which
# is RUBI's ExpandExpression in part)
FUNCS["ExpandExpression"] = (u, x) -> _expand_integrand(_s(u))
FUNCS["RationalFunctionExpand"] = function (u, x)
    u = _s(u)
    v = _expand_integrand(u)
    v.kind == SymJ.ADD && return v
    w = _split_even_binomial(u)
    w === nothing || return w
    w = _split_binomial_by_power(u)
    w === nothing || return w
    w = _split_quadratic_by_function(u)
    w === nothing ? v : w
end
# f(x) N/(a + b x + c x^2), f transcendental in x and b nonzero: RUBI's RationalFunctionExpand
# expands the rational factors on their own, here over the quadratic's two roots, and each
# f(x)/(x - r) has a rule (sin(a + b x)/(c + d x + e x^2), 4.7.7 #32; atanh(d + e x) over a
# quadratic, 7.3.5 #61). The sum, or nothing.
function _split_quadratic_by_function(u::Sym)
    fs = filter(f -> has(f, X), _factors(u))
    rs = filter(_is_rational_in_x, fs)
    (isempty(rs) || length(rs) == length(fs)) && return nothing
    all(f -> _is_rational_in_x(f) || _transcendental_in_x(f), fs) || return nothing
    r = _s(prod(rs))
    cs = _coeffs(SymJ.numer_denom(r)[2], X)
    (cs !== nothing && length(cs) == 3 && !iszero(cs[2])) || return nothing
    w = FUNCS["ExpandIntegrand"](_s(u / r), r, X)
    w.kind == SymJ.ADD ? w : nothing
end
# N/(a + b x^n), n ≥ 2 and N of degree less than n, over the binomial's roots, as RUBI's
# ExpandBinomial: with q = Rt[-a/b, n] the roots are r = (-1)^(2k/n) q and the coefficient of
# 1/(x - r) is N(r)/(n b r^(n-1)) = -r N(r)/(n a). The terms, or nothing.
function _binomial_over_roots(v::Sym)
    nu, de = SymJ.numer_denom(v)
    cs, cn = _coeffs(de, X), _coeffs(nu, X)
    (cs === nothing || cn === nothing) && return nothing
    n = length(cs) - 1
    (n >= 2 && length(cn) <= n && !iszero(cs[1]) && all(iszero, cs[2:n])) || return nothing
    a, b = cs[1], cs[n+1]
    q = FUNCS["Rt"](-a / b, n)
    # r^j for the k-th root, with q^n = -a/b
    rpow(k, j) = Sym(-1)^Sym(mod(2k * j, 2n) // n) * (j >= n ? -a / b * q^(j - n) : q^j)
    map(1:n) do k
        c = sum(cn[j+1] * rpow(k, j + 1) for j in 0:length(cn)-1)
        -c / (n * a) / (X - rpow(k, 1))
    end
end
# the same times symbolic powers of linears, (e + f x)^p: each (e + f x)^p/(x - r) is a ₂F₁,
# with x^m too an AppellF1 (1.3.2 #163-#172). Not for a rational p: (c + d x)^(1/2) has its
# own substitutions. The sum, or nothing.
function _split_binomial_by_power(u::Sym)
    ps = filter(f -> has(f, X) && !_is_rational_in_x(f), _factors(u))
    (!isempty(ps) && all(f -> f.kind == SymJ.POW && !has(f.args[2], X) &&
        !_isrational(f.args[2]) && _linear_in(f.args[1], X), ps)) || return nothing
    rest = prod(ps)
    ts = _binomial_over_roots(_s(u / rest))
    ts === nothing ? nothing : sum(t * rest for t in ts)
end
# 9.3-M#58: Int[v/(a + b u^n)], v a polynomial in u = u(x), is ExpandIntegrand[N(x)/(a + b x^n),
# x] with x -> u. Our ExpandIntegrand leaves it whole or in terms the rules for x^m/(a + b x^n)
# do; with u back in there are none, so in this rule it is split over the roots: x^2/(2 - (1 +
# x^2)^4) is a sum of terms c/(1 + x^2 - r) (1.3.1 #387-#392). n = 2 has rules of its own.
FUNCS["ExpandOverRoots"] = function (v, x)
    v = _s(v)
    cs = _coeffs(SymJ.numer_denom(v)[2], X)
    ts = cs !== nothing && length(cs) > 3 ? _binomial_over_roots(v) : nothing
    ts === nothing ? FUNCS["ExpandIntegrand"](v, x) : sum(ts)
end
_rename_head(e, h, g) = e isa AbstractVector ? Any[i == 1 && a == h ? g : _rename_head(a, h, g) for (i, a) in enumerate(e)] : e
_has_head(e, h) = e isa AbstractVector && ((!isempty(e) && e[1] == h) || any(a -> _has_head(a, h), e))
_over_roots_rule(r) = !_has_head(r["result"], "PolynomialInSubst") ? r :
    merge(Dict{String,Any}(r), Dict{String,Any}("result" => _rename_head(r["result"], "ExpandIntegrand", "ExpandOverRoots")))

# u/Q for 1.3.3 #14's Q = a + b x^2 + c x^3 + d x^4 + e x^6 (b^2 = 3 a d, b^3 = 27 a^2 e), u =
# x^m times a polynomial. RUBI's rule factors Q into three quadratics and expands; here the
# expansion is written down: with B = b/(3a) and s^3 = c/a, Q = a ((1 + B x^2)^3 + (s x)^3), and
# 1/(y^3 + z^3) is the sum over r^3 = -1 of 1/(3 r^2 z^2 (y - r z)). So u/Q is the sum of
# u/(3 a r^2 s^2 x^2 (1 - r s x + B x^2)), each reduced to L(x) + (c0 + c1 x)/(1 - r s x +
# B x^2), L of powers of x. L's coefficients are polynomials in t = r s, and over the three r
# the sum of r^k is 3 (-1)^(k/3) for k a multiple of 3 and else 0.
FUNCS["ExpandOverCubes"] = function (u, Q, x)
    u, cs = _s(u), _coeffs(_s(Q), X)
    nu, de = SymJ.numer_denom(u)
    cn, cd = _coeffs(nu, X), _coeffs(de, X)
    (cs === nothing || length(cs) != 7 || iszero(cs[1]) || iszero(cs[4]) || cn === nothing ||
        cd === nothing || !all(iszero, cd[1:end-1])) && throw(OSRError("ExpandOverCubes"))
    a, B, g = cs[1], cancel(cs[3] / (3cs[1])), cancel(cs[4] / cs[1])
    s, t = FUNCS["Rt"](g, 3), _ROOTSYMS[1]
    L, c0s, c1s = Dict{Int,Sym}(), SymJ.ZERO, SymJ.ZERO
    add!(e, v) = (L[e] = get(L, e, SymJ.ZERO) + v)
    for (i, c) in enumerate(cn)
        iszero(c) && continue
        e = i - 1 - (length(cd) - 1) - 2
        c0, c1 = SymJ.ONE, SymJ.ZERO
        for j in 1:abs(e)
            if e > 0                                         # (c0 + c1 x) x, c1 x^2 divided
                add!(e - j, c * c1 / B)
                c0, c1 = expand(-c1 / B), expand(c0 + t * c1 / B)
            else                                             # (c0 + c1 x)/x, c0/x divided
                add!(e + j - 1, c * c0)
                c0, c1 = expand(c1 + t * c0), expand(-B * c0)
            end
        end
        c0s += c * c0
        c1s += c * c1
    end
    w, out = 1 / (3a * cd[end]), SymJ.ZERO
    for (e, v) in L, (i, c) in enumerate(_coeffs(subs(expand(v), t => X), X))
        k = i - 3                                            # t^(i-1)/(r^2 s^2) = (r s)^k
        k % 3 == 0 && (out += 3w * (-1)^abs(k ÷ 3) * g^(k ÷ 3) * c * X^e)
    end
    for r in (Sym(-1), Sym(-1)^Sym(1 // 3), -Sym(-1)^Sym(2 // 3))
        out += w * s / (g * r^2) * subs(expand(c0s) + expand(c1s) * X, t => r * s) / (1 - r * s * X + B * X^2)
    end
    _s(out)
end

# Mathematica evaluates an active trig function of a product with the factor I (Sin[I w] =
# I Sinh[w], Tan[I w] = I Tanh[w], ...); RUBI's inert lower-case ones stay. SymJOSR maps both
# to the same functions (heads.jl), so the active heads of a rule's result do it here. 4.7.5's
# substitutions rely on it: for cos(tanh(x)), FunctionOfTrig gives v = i x and d =
# FreeFactors[Tan[v]] is i, so the new variable is Tan[v]/d = tanh(x) and the integrand
# cos(x)/(1 - x^2) (6.3.2 #201-#203, 6.4.2 #180); with tan(i x) kept, FunctionOfQ was false.
function _active_trig(n::Symbol, a::Sym)
    if a.kind == SymJ.MUL || isequal(a, Sym(im))
        w = expand(a / Sym(im))
        if !_has_imaginary(w)
            f, c = _TRIG_TO_HYP[n]
            return Sym(c) * apply_function(f, Sym[w])
        end
    end
    apply_function(n, Sym[a])
end
# Only Tan and Cot, the variables of 4.7.5's substitutions: with Sin and Cos too, 4.5 rules
# that write a csc of an imaginary argument as 1/Sin[...] (Int[(c + d x)^m/(a + b csc)^2]
# by ExpandIntegrand) gave sinh forms that were not integrated in time (7.6.2 #13, which
# goes on through the trig rules: RUBI's hyperbolic rules would take the sinh forms).
for (k, n) in ("Tan" => :tan, "Cot" => :cot)
    FUNCS[k] = a -> _active_trig(n, _s(a))
end
# Sin[v] and Cos[v] only in 4.7.5's own substitutions, the rules With[{v = FunctionOfTrig[u,
# x]}, ...]: for exp(n sinh(w)) sinh(2 w), v is i w and the new variable sinh(w) (6.7.1
# #1004-#1011). Not when u has trig functions of v, written so by 4.1.0.1's rule.
_has_linear_fn(u, names) = u isa Sym && has(u, X) &&
    ((u.kind == SymJ.FN && u.name in names && length(u.args) == 1 && _linear_in(u.args[1], X)) ||
     any(a -> _has_linear_fn(a, names), u.args) || any(a -> _has_linear_fn(a, names), u.exps))
for (k, n) in ("ActiveSin" => :sin, "ActiveCos" => :cos)
    FUNCS[k] = (v, u) -> _has_linear_fn(_s(u), _TRIG) ? apply_function(n, Sym[_s(v)]) : _active_trig(n, _s(v))
end
_active_heads(e) = !(e isa AbstractVector) ? e :
    e == Any["Sin", "v"] ? Any["ActiveSin", "v", "u"] : e == Any["Cos", "v"] ? Any["ActiveCos", "v", "u"] : Any[_active_heads(a) for a in e]
function _active_trig_rule(r)
    res = r["result"]
    (res isa AbstractVector && length(res) == 3 && res[1] == "With" && res[2] == Any["List", Any["Set", "v", Any["FunctionOfTrig", "u", "x"]]]) || return r
    merge(Dict{String,Any}(r), Dict{String,Any}("result" => _active_heads(res)))
end
