# PowerVariableExpn, PolynomialInQ and PolynomialInSubst, from RUBI's
# IntegrationUtilityFunctions.m (RuleBasedIntegration/Rubi, MIT License).

# (the parts of an expression, as Mathematica's u[[i]]: _parts, _map_parts and
# _calculusq, in fractional.jl)

# ---- PowerVariableExpn[u, m, x]: for m an integer and u = f[(c x)^n] with g = GCD[m, n] > 1,
# {x^(m/g) f[(c x)^(n/g)], g, c}; else False. (Missing, it kept 9.3 #49 and #50, the
# substitution t = x^g, from loading.)
function _pv_degree(u::Sym, m, c, x::Sym)
    has(u, x) || return (m, c)
    (isatom(u) || _calculusq(u)) && return false
    if ispow(u)
        b, e = base_exp(u)
        q = b / x
        if !has(q, x)
            (iszero(m) || (isequal(m, e) && isequal(c, q))) && return (e, q)
            if _isinteger(e) && _isinteger(m) && gcd(Int(_rat(e)), Int(_rat(m))) > 1 && isequal(c, q)
                return (Sym(gcd(Int(_rat(e)), Int(_rat(m)))), c)
            end
            return false
        end
    end
    lst = (m, c)
    for p in _parts(u)
        lst = _pv_degree(p, lst[1], lst[2], x)
        lst === false && return false
    end
    lst
end
function _pv_subst(u::Sym, m, x::Sym)
    (!has(u, x) || isatom(u) || _calculusq(u)) && return u
    ispow(u) && !has(powbase(u) / x, x) && return x^(powexp(u) / m)
    _map_parts(p -> _pv_subst(p, m, x), u)
end
FUNCS["PowerVariableExpn"] = function (u, m, x)
    u, m, x = _s(u), _s(m), _s(x)
    _isinteger(m) || return false
    lst = _pv_degree(u, m, SymJ.ONE, x)
    lst === false && return false
    g, c = Sym(lst[1]), Sym(lst[2])
    Any[x^(m / g) * _pv_subst(u, g, x), g, c]
end

# ---- PolynomialInQ[u, v, x]: u is a polynomial in v; PolynomialInSubst[u, v, x]: that
# polynomial, in x. (Missing, they kept 9.3 #58 from loading.)
function _poly_in_q(u::Sym, v::Sym, x::Sym)
    isequal(u, v) && return true
    isatom(u) && return !isequal(u, x)
    if ispow(u)
        ispow(v) && isequal(powbase(u), powbase(v)) && return FUNCS["IGtQ"](powexp(u) / powexp(v), 0)
        return FUNCS["IGtQ"](powexp(u), 0) && _poly_in_q(powbase(u), v, x)
    end
    (issum(u) || isprod(u)) && return all(p -> _poly_in_q(p, v, x), _parts(u))
    false
end
FUNCS["PolynomialInQ"] = function (u, v, x)
    u, v, x = _s(u), _s(v), _s(x)
    _poly_in_q(u, _s(FUNCS["NonfreeFactors"](FUNCS["NonfreeTerms"](v, x), x)), x)
end
function _poly_in_subst(u::Sym, v::Sym, x::Sym)
    isequal(u, v) && return x
    isatom(u) && return u
    if ispow(u)
        ispow(v) && isequal(powbase(u), powbase(v)) && return x^(powexp(u) / powexp(v))
        return _poly_in_subst(powbase(u), v, x)^powexp(u)
    end
    _map_parts(p -> _poly_in_subst(p, v, x), u)
end
FUNCS["PolynomialInSubst"] = function (u, v, x)
    u, v, x = _s(u), _s(v), _s(x)
    w = _s(FUNCS["NonfreeTerms"](v, x))
    r = _poly_in_subst(u, _s(FUNCS["NonfreeFactors"](w, x)), x)
    subs(r, x => (x - _s(FUNCS["FreeTerms"](v, x))) / _s(FUNCS["FreeFactors"](w, x)))
end
