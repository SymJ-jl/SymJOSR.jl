# RUBI's predicates (rule guards), after the definitions in RUBI's
# IntegrationUtilityFunctions.m. As there, the order predicates (GtQ, LtQ, ...) hold
# only for real numeric arguments: GtQ[a, 0] is false for a symbol a. Approximations of
# RUBI's heuristics are marked.

using SymJ: has, simplify, expand, free_symbols, N

_s(v) = v isa Sym ? v : Sym(v)
_isnum(u) = u isa Sym && u.kind == SymJ.NUMBER
_isexact(u) = _isnum(u) && SymJ.isexact(u.num)
_isrational(u) = _isexact(u)
_isinteger(u) = _isexact(u) && isinteger(u)
_rat(u) = Rational{BigInt}(u.num)       # exact number as a Julia Rational

# the value of a constant expression as a Julia number, or nothing
function _numval(u)
    u isa Number && return u
    u isa Sym || return nothing
    _isnum(u) && return SymJ.isexact(u.num) ? Rational{BigInt}(u.num) : Float64(u.num)
    isempty(free_symbols(u)) || return nothing
    v = try
        N(u)
    catch
        return nothing
    end
    v isa Number ? v : nothing
end
# (as RUBI's GtQ, N[Together[u]]: with symbols, over a common denominator first, so
# b/(b c' - a d') with c' = b c/(b c - a d), d' = b d/(b c - a d) is 1. Without it,
# 1.1.1.2 #32 never hands over to #31 and rewrites its own result until the timeout.)
function _realval(u)
    v = _numval(u)
    if v === nothing && u isa Sym && !isempty(free_symbols(u))
        w = try cancel(u) catch err; err isa InterruptException && rethrow(); return nothing end
        v = isempty(free_symbols(w)) ? _numval(w) : nothing
    end
    v === nothing && return nothing
    v isa Real && return v
    abs(imag(v)) <= 1e-12 * max(1, abs(real(v))) ? real(v) : nothing
end

# u == v as expressions. As RUBI's EqQ, PossibleZeroQ[u - v] first: a difference clearly
# nonzero at a generic point (in Float64, confirmed to 256 bits) is not zero. Otherwise exactly: a
# rational expression in its symbols (+, *, integer powers) over a common denominator,
# which decides it; simplify otherwise. (cancel first took most of 2.3 #105's time:
# Int[F^u (v + w) y] tries EqQ[D[v y/(u' log F)], w y] for each way to split the sum
# v + w, 23 s for 8.3 #120's partial fractions; simplify on the large polynomial
# differences of 1.1.3.x guards took seconds a call.)
function _eq(u, v)
    d = _s(u) - _s(v)
    iszero(d) && return true
    _isnum(d) && return false
    _numerically_nonzero(d, _s(u), _s(v)) && return false
    if _is_ratexpr(d)
        w = try cancel(d) catch err; err isa InterruptException && rethrow(); nothing end
        w === nothing || return iszero(w)
    end
    iszero(simplify(d))
end

# the value of u at a generic complex point (the same point for each call: x and the
# symbols in order), or nothing when it can't be computed
function _value_at(u::Sym, x::Sym = Sym(:𝓍), xv = 0.43 + 0.29im)
    syms = sort!(filter(s -> !isequal(s, x), collect(SymJ.free_symbols(u))); by = string)
    ps = Pair[s => Sym(0.31 + 0.07k + (0.17 + 0.05k) * im) for (k, s) in enumerate(syms)]
    has(u, x) && push!(ps, x => Sym(xv))
    try
        v = ComplexF64(SymJ._evalc(isempty(ps) ? u : subs(u, ps...)))
        isfinite(v) ? v : nothing
    catch err
        err isa InterruptException && rethrow()
        nothing
    end
end
# the same, to 256 bits, at an exact rational point (subs, then SymJ's evaluator in
# Complex{BigFloat}); nothing when it can't be computed (a function without a BigFloat
# method). (Naming the symbols' values instead, _ev(u, _Named((; a = …)), …), compiled
# the evaluator again for each set of names: 15 s for 200 guards.)
function _value_big(u::Sym, x::Sym = Sym(:𝓍), xv = 43 // 100 + 29 // 100 * im)
    syms = sort!(filter(s -> !isequal(s, x), collect(SymJ.free_symbols(u))); by = string)
    ps = Pair[s => Sym((31 + 7k) // 100 + (17 + 5k) // 100 * im) for (k, s) in enumerate(syms)]
    has(u, x) && push!(ps, x => Sym(xv))
    try
        w = isempty(ps) ? u : subs(u, ps...)
        setprecision(BigFloat, 256) do
            v = SymJ._ev(w, SymJ._Named(NamedTuple()), Complex{BigFloat}, Ref{Union{Nothing,Sym}}(nothing))
            v isa Number && isfinite(v) ? Complex{BigFloat}(v) : nothing
        end
    catch err
        err isa InterruptException && rethrow()
        nothing
    end
end
# d = u - v is not zero at a generic point: clearly nonzero in Float64 (relative to |u| +
# |v|), and still so evaluated to 256 bits, where an exact zero's value is its rounding
# error, ~1e-77 of the sizes of what is added ("nonzero" there: over 1e-40 of 1 + |u| +
# |v|). The 256-bit value only confirms a Float64 "nonzero": in Float64, EqQ[h^2 - 2 g h
# - g^2, 0] with g, h ~ 10^8 in sqrt(2), 1.2.1.5 #48's guard after #54, has terms ~ 10^17
# and a value ~ 10 (1.2.1.5 #78, #85, ...: #54 then took its own results again and again).
function _numerically_nonzero(d::Sym, u::Sym, v::Sym)
    dv = _value_at(d)
    dv === nothing && return false
    uv, vv = _value_at(u), _value_at(v)
    scale = 1 + (uv === nothing ? 0.0 : abs(uv)) + (vv === nothing ? 0.0 : abs(vv))
    abs(dv) > 1e-8 * scale || return false
    db = _value_big(d)
    db === nothing && return false
    abs(db) > big(10.0)^-40 * scale
end

# built from symbols and exact numbers with +, * and integer powers
function _is_ratexpr(u::Sym)
    k = u.kind
    k == SymJ.SYMBOL && return true
    k == SymJ.NUMBER && return SymJ.isexact(u.num)
    k == SymJ.POW && return _isinteger(u.args[2]) && _is_ratexpr(u.args[1])
    (k == SymJ.ADD || k == SymJ.MUL) || return false
    SymJ.isexact(u.num) || return false
    all(_isinteger, u.exps) || return false
    all(_is_ratexpr, u.args)
end

_all(f, u::AbstractVector) = all(f, u)
_all(f, u) = f(u)

# ---- structure and value

@osrfunc FreeQ(u, x) = _all(t -> !(t isa Sym) || !has(t, _s(x)), u)
# a function as a value (a head slot's, F in F[u], or a name such as Cot): compared by
# name, as MemberQ does; nothing when neither side is one. (EqQ[F, Cot] threw, which a
# constraint takes as false: the 4.7.5 rules guarded by Or[EqQ[F, Cot], EqQ[F, cot]]
# never applied.)
# (a Sym is a Function too: SymJ's expressions are callable)
_isfunctionvalue(u) = !(u isa Sym) && (u isa Function || u isa FuncName)
function _same_function(u, v)
    (_isfunctionvalue(u) || _isfunctionvalue(v)) || return nothing
    _isfunctionvalue(u) && _isfunctionvalue(v) && _fname(u) === _fname(v)
end
@osrfunc EqQ(u, v) = (r = _same_function(u, v)) === nothing ? _eq(u, v) : r
@osrfunc NeQ(u, v) = (r = _same_function(u, v)) === nothing ? !_eq(u, v) : !r
@osrfunc IntegerQ(u) = _isinteger(u)
FUNCS["IntegersQ"] = (us...) -> all(_isinteger, us)
FUNCS["RationalQ"] = (us...) -> all(_isrational, us)
FUNCS["FractionQ"] = (us...) -> all(u -> _isrational(u) && !_isinteger(u), us)
FUNCS["HalfIntegerQ"] = (us...) -> all(u -> _isrational(u) && denominator(_rat(u)) == 2, us)
@osrfunc EvenQ(u) = _isinteger(u) && iseven(numerator(_rat(u)))
@osrfunc OddQ(u) = _isinteger(u) && isodd(numerator(_rat(u)))
@osrfunc IGtQ(u, n) = _isinteger(u) && _rat(u) > _rat(_s(n))
@osrfunc ILtQ(u, n) = _isinteger(u) && _rat(u) < _rat(_s(n))
@osrfunc IGeQ(u, n) = _isinteger(u) && _rat(u) >= _rat(_s(n))
@osrfunc ILeQ(u, n) = _isinteger(u) && _rat(u) <= _rat(_s(n))

function _cmp(op, us)
    vs = map(_realval, us)
    any(isnothing, vs) && return false
    all(i -> op(vs[i], vs[i+1]), 1:length(vs)-1)
end
FUNCS["GtQ"] = (us...) -> _cmp(>, us)
FUNCS["LtQ"] = (us...) -> _cmp(<, us)
FUNCS["GeQ"] = (us...) -> _cmp(>=, us)
FUNCS["LeQ"] = (us...) -> _cmp(<=, us)
FUNCS["Greater"] = FUNCS["GtQ"]
FUNCS["Less"] = FUNCS["LtQ"]
FUNCS["GreaterEqual"] = FUNCS["GeQ"]
FUNCS["LessEqual"] = FUNCS["LeQ"]
@osrfunc Equal(u, v) = _eq(u, v)
@osrfunc Unequal(u, v) = !_eq(u, v)
@osrfunc Not(b) = !truthy(b)
# TrueQ[u]: u is True (RUBI's guards on its settings, !TrueQ[$UseGamma])
@osrfunc TrueQ(u) = u === true
@osrfunc FalseQ(u) = u === false

# And, Or, If: arguments evaluated as needed
SPECIAL["And"] = (as, c) -> all(a -> truthy(ev(a, c)), as)
SPECIAL["Or"] = (as, c) -> any(a -> truthy(ev(a, c)), as)
SPECIAL["If"] = (as, c) -> truthy(ev(as[1], c)) ? ev(as[2], c) :
    length(as) >= 3 ? ev(as[3], c) : throw(OSRError("If without else"))

# PosQ: u "looks positive". RUBI's PosAux: a number by its real part (or imaginary part
# when that is 0); an odd power by its base; a product by its first factor and the rest;
# a sum by its first term; anything else true. Mathematica orders a sum with its number
# first, then terms in its canonical order, which is not SymJ's, so for sums this is an
# approximation (the rules stay correct; the form of the answer may differ).
function _posq(u)
    u = _s(u)
    _isrational(u) && return _rat(u) > 0
    v = _numval(u)
    if v !== nothing
        r, i = real(v), imag(v)
        return abs(r) <= 1e-12 * max(1, abs(i)) ? i > 0 : r > 0
    end
    k = u.kind
    if k == SymJ.POW
        e = u.args[2]
        return _isinteger(e) && isodd(numerator(_rat(e))) ? _posq(u.args[1]) : true
    elseif k == SymJ.MUL
        c = u.num
        iszero(c) && return false
        isone(c) || return (c > 0) == _posq(u / Sym(c))
        fs = [a^e for (a, e) in zip(u.args, u.exps)]
        length(fs) == 1 && return _posq(fs[1])
        return _posq(fs[1]) == _posq(prod(fs[2:end]))
    elseif k == SymJ.ADD
        iszero(u.num) || return u.num > 0
        return _posq(Sym(u.coefs[1]) * u.args[1])
    end
    true
end
@osrfunc PosQ(u) = _posq(u)
@osrfunc NegQ(u) = !_eq(u, 0) && !_posq(u)

# SumBaseQ[u]: u is a sum, or a sum to an odd power
function _sum_base(u)
    u = _s(u)
    u.kind == SymJ.ADD && return true
    u.kind == SymJ.POW && _isinteger(u.args[2]) && isodd(numerator(_rat(u.args[2]))) && _sum_base(u.args[1])
end
@osrfunc SumBaseQ(u) = _sum_base(u)
# SplitProduct[f, u]: the list {v, u/v} for the first factor v of u with f[v], else False.
# 1.1.3.1 #53 and 1.1.3.2 #89, 1/(a + b x^4) and x^2/(a + b x^4) with a/b positive, want
# no sum among the factors of a and b: AtomQ[SplitProduct[SumBaseQ, a]].
@osrfunc function SplitProduct(f, u)
    u = _s(u)
    fs = _factors(u)
    i = findfirst(v -> _applyhead(f, (v,)) === true, fs)
    i === nothing ? false : Any[fs[i], _s(u / fs[i])]
end
# LeafCount: the size of the expression tree, as Mathematica counts it (approximately)
function leafcount(u)
    u isa Sym || return 1
    k = u.kind
    k in (SymJ.SYMBOL, SymJ.CONSTANT, SymJ.PARAMETER) && return 1
    k == SymJ.NUMBER && return _isinteger(u) ? 1 : 3
    if k == SymJ.ADD
        n = 1 + (iszero(u.num) ? 0 : 1)
        for (a, c) in zip(u.args, u.coefs)
            n += leafcount(a) + (isone(c) ? 0 : 2)
        end
        return n
    elseif k == SymJ.MUL
        n = 1 + (isone(u.num) ? 0 : 1)
        for (a, e) in zip(u.args, u.exps)
            n += isone(e) ? leafcount(a) : 1 + leafcount(a) + leafcount(e)
        end
        return n
    end
    1 + sum(leafcount, u.args; init = 0) + sum(leafcount, u.exps; init = 0)
end
@osrfunc LeafCount(u) = Sym(leafcount(u))

# SimplerQ[u, v]: u is simpler than v. RUBI compares numbers by size and otherwise by
# structure; this keeps the number rules and uses leaf counts for the rest (approximate).
function _simplerq(u, v)
    u, v = _s(u), _s(v)
    if _isinteger(u) && _isinteger(v)
        a, b = abs(_rat(u)), abs(_rat(v))
        return a == b ? _rat(v) < 0 : a < b
    end
    _isinteger(u) && return true
    _isinteger(v) && return false
    _isrational(u) && _isrational(v) &&
        return denominator(_rat(u)) == denominator(_rat(v)) ? abs(numerator(_rat(u))) < abs(numerator(_rat(v))) :
               denominator(_rat(u)) < denominator(_rat(v))
    _isnum(u) && return true
    _isnum(v) && return false
    leafcount(u) < leafcount(v)
end
@osrfunc SimplerQ(u, v) = _simplerq(u, v)

# SumSimplerQ[u, v]: u + v is simpler than u, as RUBI's. For rationals, adding v takes u
# towards zero (or past it: v > 0 and u < -1, or v < 0 and u >= -v). Otherwise each term w of
# v, rational ones aside when v is a sum, has a term r w in u with r < -1/2 (or r = -1/2 and
# that term negative): m - 2 is simpler after adding 1, and m is not.
function _sumsimplerq(u, v)
    u, v = _s(u), _s(v)
    if _isrational(u) && _isrational(v)
        a, b = _rat(u), _rat(v)
        return b == 0 ? false : b > 0 ? a < -1 : a >= -b
    end
    ts, ws = _terms(expand(u)), _terms(expand(v))
    all(w -> (length(ws) > 1 && _isrational(w)) || any(t -> _cancels_term(t, w), ts), ws)
end
function _cancels_term(t::Sym, w::Sym)
    iszero(w) && return false
    r = _s(t / w)
    _isrational(r) || return false
    q = _rat(r)
    q < -1 // 2 || (q == -1 // 2 && _negative_coefficient(t))
end
_negative_coefficient(t::Sym) = _isrational(t) ? _rat(t) < 0 : t.kind == SymJ.MUL && real(t.num) < 0
@osrfunc SumSimplerQ(u, v) = _sumsimplerq(u, v)

# ---- polynomials in x

# u as a polynomial in x: its coefficients, lowest degree first, or nothing. Remembered
# for the rest of an integration: the guards (PolyQ, LinearQ, Coefficient, Expon, …) ask
# again and again about the same parts of the integrands, as each is tried against many
# rules. 99% of the calls repeated one already made (770,000 calls, 11,000 distinct, 24 s
# of the 53 s of guards on a 227-problem sample). The vector is shared: not modified.
function _coeffs(u, x)
    u, x = _s(u), _s(x)
    st = _state()
    st === _NO_CALL && return _coeffs_uncached(u, x)
    get!(() -> _coeffs_uncached(u, x), st.coeffs, (u, x))
end
function _coeffs_uncached(u, x)
    x = _s(x)
    x.kind == SymJ.SYMBOL && !_maybe_poly(_s(u), x) && return nothing
    u = expand(_s(u))
    has(u, x) || return Sym[u]
    if _power_of_symbol(x) !== nothing
        b, k = _power_of_symbol(x)
        _not_poly_in_power(u, x) && return nothing
        cs = _coeffs(u, b)
        return cs === nothing ? nothing : cs[1:k:end]
    end
    # SymJ's own test first: a Poly that fails throws, ~1 ms at the search's stack depth
    SymJ.ispolynomial(u, x) || return nothing
    try
        p = SymJ.Poly(u, x)
        d = SymJ.degree(p)
        cs = SymJ.coefficients(p)
        length(cs) == d + 1 ? Sym[_s(c) for c in reverse(cs)] : _coeffs_slow(u, x, d)
    catch
        nothing
    end
end
# A polynomial in x = b^k (b a symbol, k > 1; x^2 in the x^n rules) is one in b with
# only powers that are multiples of k, and its coefficients are every k-th one in b.
# SymJ's Poly(u, b^k) took b^k literally until SymJ #291, and threw for g^2 x^4 + 2 f g
# x^2 + f^2 in x^2 ("the coefficient g^2 x^4 + f^2 depends on it"): Coefficient, PolyQ and the like were
# wrong there, and each throw cost ~1 ms at the search's stack depth (3,800 in 200 s).
_power_of_symbol(x::Sym) = (x.kind == SymJ.POW && x.args[1].kind == SymJ.SYMBOL && _isinteger(x.args[2]) && _rat(x.args[2]) > 1) ?
    (x.args[1], Int(_rat(x.args[2]))) : nothing
# x = b^k and u is not a polynomial in x: not one in b, or with a power of b that is not a
# multiple of k
function _not_poly_in_power(u::Sym, x::Sym)
    b, k = _power_of_symbol(x)
    _maybe_poly(u, b) || return true
    for t in _terms(u)
        e = _power_of(t, b)
        (e === nothing || e % k != 0) && return true
    end
    false
end
# the power of the symbol b in the term t (a product of powers), or nothing
function _power_of(t::Sym, b::Sym)
    has(t, b) || return 0
    isequal(t, b) && return 1
    if t.kind == SymJ.POW
        return isequal(t.args[1], b) && _isinteger(t.args[2]) ? _rat(t.args[2]) : nothing
    end
    t.kind == SymJ.MUL || return nothing
    e = 0
    for (a, x) in zip(t.args, t.exps)
        has(a, b) || continue
        (isequal(a, b) && _isinteger(x)) || return nothing
        e += _rat(x)
    end
    e
end

# u could be a polynomial in x: x is not inside a function, nor raised to a power that is
# not a nonnegative integer. A quick test before expand and Poly, which were most of the
# time of guards on trig integrands (PolyQ, LinearQ: 500 calls, 2.7 s for one problem).
function _maybe_poly(u::Sym, x::Sym)
    has(u, x) || return true
    k = u.kind
    k == SymJ.SYMBOL && return true
    k == SymJ.FN && return false
    if k == SymJ.POW
        e = u.args[2]
        return _isinteger(e) && _rat(e) >= 0 && _maybe_poly(u.args[1], x)
    end
    for (i, a) in enumerate(u.args)
        if k == SymJ.MUL && has(a, x)
            e = u.exps[i]
            (_isinteger(e) && _rat(e) >= 0) || return false
        end
        _maybe_poly(a, x) || return false
    end
    true
end

function _coeffs_slow(u, x, d)
    terms = u.kind == SymJ.ADD ? [Sym(c) * a for (a, c) in zip(u.args, u.coefs)] : Sym[u]
    u.kind == SymJ.ADD && !iszero(u.num) && push!(terms, Sym(u.num))
    cs = fill(SymJ.ZERO, d + 1)
    for t in terms
        k = 0
        if t == x
            k = 1
        elseif t.kind == SymJ.POW && t.args[1] == x
            k = Int(_rat(t.args[2]))
        elseif t.kind == SymJ.MUL
            i = findfirst(==(x), t.args)
            i === nothing || (k = Int(_rat(t.exps[i])))
        end
        cs[k+1] += k == 0 ? t : t / x^k
    end
    cs
end

FUNCS["PolyQ"] = function (u, x, n = nothing)
    x isa AbstractVector && return false
    x = _s(x)
    # PolyQ[u, x^n]: as RUBI, a polynomial in x itself, with only powers of x^n (n a
    # positive integer), or for other v, coefficients in x^v free of x. (Not "free of
    # the subterm x^n": (1 + a x)/(1 - a x) was a polynomial of degree 0 in x^2, and
    # 1.1.3.7 #12 expanded it again and again.)
    if x.kind == SymJ.POW && x.args[1].kind == SymJ.SYMBOL && n === nothing
        b, v = x.args
        if _isinteger(v) && _rat(v) > 0
            cs = _coeffs(u, b)
            (cs === nothing || any(c -> has(c, b), cs)) && return false
            k = Int(_rat(v))
            return all(i -> i % k == 0 || iszero(cs[i+1]), 0:length(cs)-1)
        end
        cs = _coeffs(u, x)
        return cs !== nothing && !any(c -> has(c, b), cs)
    end
    cs = _coeffs(u, x)
    cs === nothing && return false
    any(c -> has(c, _s(x)), cs) && return false
    n === nothing && return true
    _isinteger(n) ? length(cs) - 1 == _rat(n) : false
end
FUNCS["PolynomialQ"] = FUNCS["PolyQ"]
# LinearQ[u, x], QuadraticQ[u, x]: u of degree 1 (2) in x; for a list u, each element is.
# (The list form guards 45 rules, on products of several linear or quadratic factors:
# LinearQ[{u, v, w}, x]. It threw, which guards_hold takes as false, so those rules never
# applied, and the throws were about half the integration time of the test sample.)
@osrfunc LinearQ(u, x) = u isa AbstractVector ? all(v -> FUNCS["LinearQ"](v, x), u) :
    FUNCS["PolyQ"](u, x, Sym(1)) && !iszero(_coeffs(u, x)[2])
@osrfunc QuadraticQ(u, x) = u isa AbstractVector ? all(v -> FUNCS["QuadraticQ"](v, x), u) :
    FUNCS["PolyQ"](u, x, Sym(2)) && !iszero(_coeffs(u, x)[3])
# MonomialQ[u, x]: u is a*x^n with a and n free of x (RUBI's MatchQ[u, a_.*x^n_. /; FreeQ[{a, n}, x]];
# for a list, each element is). (Missing, it kept 1.3.3 #15 and 1.4.1 #86 from loading.)
function _monomialq(u, x)
    v, x = _s(u), _s(x)
    has(v, x) || return false
    w = FUNCS["NonfreeFactors"](v, x)
    isequal(w, x) && return true
    w.kind == SymJ.POW && isequal(w.args[1], x) && !has(w.args[2], x)
end
@osrfunc MonomialQ(u, x) = u isa AbstractVector ? all(v -> _monomialq(v, x), u) : _monomialq(u, x)
# Expon[u, x]: the degree of the polynomial u in x; Expon[u, x, Min], the lowest power of
# x in it (Max: the degree). The With of 1.3.3 #15 (and RUBI's 1.4.1 #86) needs Min.
FUNCS["Expon"] = function (u, x, h = nothing)
    cs = _coeffs(u, x)
    cs === nothing && throw(OSRError("Expon"))
    hn = h isa FuncName ? h.name : h
    (hn === nothing || hn == "Max") && return Sym(length(cs) - 1)
    hn == "Min" || throw(OSRError("Expon: " * string(hn)))
    k = findfirst(!iszero, cs)
    Sym(k === nothing ? 0 : k - 1)
end
# Exponent[u, x] (Mathematica's): the largest power of x in u expanded; for a polynomial,
# Expon. (Unsupported until now, it kept 2.3 #104 and #106 from loading: #104 writes
# F^v G^w as one exponential E^(v Log[F] + w Log[G]) when that exponent has degree at most
# 2, the step 4.7.7's F^u Sin[v]^n -> ExpandTrigToExp needs for F^(c x^2 + a) sin(e x + d).)
function _exponent_in(t::Sym, x::Sym)
    has(t, x) || return 0 // 1
    isequal(t, x) && return 1 // 1
    if t.kind == SymJ.POW
        b, e = t.args
        isequal(b, x) && _isrational(e) && return _rat(e)
        _isinteger(e) && (k = _exponent_in(b, x); k !== nothing) && return k * _rat(e)
        return nothing
    end
    if t.kind == SymJ.MUL
        k = 0 // 1
        for (a, e) in zip(t.args, t.exps)
            has(a, x) || continue
            _isrational(e) || return nothing
            ka = _exponent_in(a, x); ka === nothing && return nothing
            k += ka * _rat(e)
        end
        return k
    end
    nothing
end
FUNCS["Exponent"] = function (u, x)
    u, x = _s(u), _s(x)
    cs = _coeffs(u, x)
    cs === nothing || return Sym(length(cs) - 1)
    ks = [_exponent_in(t, x) for t in _terms(expand(u))]
    any(isnothing, ks) && throw(OSRError("Exponent"))
    Sym(maximum(ks))
end

FUNCS["Coefficient"] = function (u, x, n = Sym(1))
    cs = _coeffs(u, x)
    cs === nothing && throw(OSRError("Coefficient: not a polynomial"))
    k = Int(_rat(n))
    0 <= k < length(cs) ? cs[k+1] : SymJ.ZERO
end
FUNCS["Coeff"] = FUNCS["Coefficient"]

# ComplexFreeQ[u]: no complex number in u. SymJ's i is (-1)^(1/2): a negative number to a
# power that is not an integer (as a power, or as a factor of a product)
_negroot(b::Sym, e::Sym) = _isrational(b) && _rat(b) < 0 && _isrational(e) && !_isinteger(e)
function _complex_free(u::Sym)
    isreal(u.num) || return false
    u.kind == SymJ.ADD && !all(isreal, u.coefs) && return false
    u.kind == SymJ.POW && _negroot(u.args[1], u.args[2]) && return false
    u.kind == SymJ.MUL && any(((b, e),) -> _negroot(b, e), zip(u.args, u.exps)) && return false
    all(_complex_free, u.args) && all(_complex_free, u.exps)
end
FUNCS["ComplexFreeQ"] = u -> u isa AbstractVector ? all(v -> _complex_free(_s(v)), u) : _complex_free(_s(u))
