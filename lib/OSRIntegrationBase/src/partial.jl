# Integrals that cancel. A sum's terms may have no elementary antiderivative and the sum have
# one: RUBI integrates x/cosh(x)^(3/2) and x sqrt(cosh(x)) by parts (6.2.1 #71), keeps what it
# can't integrate as an inert integral, and the two cancel. So, for a kernel with keeps_partial,
# an integrand that no rule integrates gives Int(u), and the first rule result that left an
# integral in it is kept as its partial result. A rule result with integrals in it has them
# replaced by their partial results, up to 8 rounds. It is taken only if none is left, or if
# those left have coefficient zero.

inert_int(K, u) = fncall(K, :Int, [u, intvar(K)])
function _ints!(out, K, u)
    if isfn(u, :Int)
        any(v -> isequal(v, u), out) || push!(out, u)
    elseif isfn(u)
        foreach(a -> _ints!(out, K, a), fnargs(u))
    elseif issum(u)
        foreach(t -> _ints!(out, K, t), terms(K, u))
    elseif isprod(u) || ispow(u)
        foreach(((b, e),) -> (_ints!(out, K, b); _ints!(out, K, e)), isprod(u) ? factorpairs(u) : (base_exp(K, u),))
    end
    out
end
has_int(K, u) = _isexpr(K, u) && !isempty(_ints!([], K, u))

# u with each integral replaced by f(integral)
function _map_ints(f, K, u)
    isfn(u, :Int) && return f(u)
    has_int(K, u) || return u
    g(w) = _map_ints(f, K, w)
    issum(u) && return add(K, map(g, terms(K, u)))
    isprod(u) && return mul(K, [number(K, coef(u)); [pow(K, g(b), g(e)) for (b, e) in factorpairs(u)]])
    ispow(u) && return ((b, e) = base_exp(K, u); pow(K, g(b), g(e)))
    fncall(K, fnname(u), map(g, fnargs(u)))
end

function fill_partials(st, v)
    K = st.rules.K
    isempty(st.partial) && return nothing
    for _ in 1:8
        any(n -> haskey(st.partial, fnargs(n)[1]), _ints!([], K, v)) || return _zero_ints(K, v)
        v = _map_ints(n -> get(st.partial, fnargs(n)[1], n), K, v)
        has_int(K, v) || return v
    end
end
# v without its integrals when each one's coefficient is zero, which its form need not show
function _zero_ints(K, v)
    ns = _ints!([], K, v)
    ts = [fresh(K, "I") for _ in ns]
    w = _map_ints(n -> ts[findfirst(m -> isequal(m, n), ns)], K, v)
    for t in ts
        c = derivative(K, w, t)
        !has(c, t) && isazero(K, c) || return nothing
    end
    foldl((w, t) -> subst(K, w, t, zero_(K)), ts; init = w)
end
