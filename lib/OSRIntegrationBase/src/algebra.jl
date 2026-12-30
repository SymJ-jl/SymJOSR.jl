# Algebra for the rules, on the kernel's accessors, so that it does not depend on what a
# package's own expand and simplify do.

# ---- expansion

# A sum of terms coefficient * Π atom^exponent, the exponents numbers. An atom is whatever is
# not a sum, product or power with a number for exponent: x, log(x), x^m; or a sum to a power
# that is not a positive integer.
const Monomial = Vector{Pair{Int,Rational{BigInt}}}       # atom's index => exponent, sorted
struct Atoms
    list::Vector{Any}
    index::Dict{Any,Int}
end
Atoms() = Atoms(Any[], Dict{Any,Int}())
_atom!(A, u) = get!(() -> (push!(A.list, u); length(A.list)), A.index, u)
const Terms = Dict{Monomial,Any}

_num1(v) = v isa Integer ? Rational{BigInt}(v) : v isa Rational ? Rational{BigInt}(v) : v
function _addto!(d::Terms, m, c)
    v = get(d, m, 0 // big(1)) + c
    iszero(v) ? delete!(d, m) : (d[m] = v)
    d
end
function _mono(a::Monomial, b::Monomial)
    out = Monomial()
    i = j = 1
    while i <= length(a) || j <= length(b)
        if j > length(b) || (i <= length(a) && a[i][1] < b[j][1])
            push!(out, a[i]); i += 1
        elseif i > length(a) || b[j][1] < a[i][1]
            push!(out, b[j]); j += 1
        else
            e = a[i][2] + b[j][2]
            iszero(e) || push!(out, a[i][1] => e)
            i += 1; j += 1
        end
    end
    out
end
function _times(p::Terms, q::Terms)
    length(p) * length(q) > 20_000 && throw(OSRError("expand: too large"))
    out = Terms()
    for (m, c) in p, (n, d) in q; _addto!(out, _mono(m, n), c * d); end
    out
end
_constant(c) = iszero(c) ? Terms() : Terms(Monomial() => _num1(c))
function _expand(K, u, A)::Terms
    isnum(u) && return _constant(numval(u))
    if issum(u)
        out = Terms()
        for t in terms(K, u), (m, c) in _expand(K, t, A); _addto!(out, m, c); end
        return out
    end
    if isprod(u)
        out = _constant(coef(u))
        for (b, e) in factorpairs(u); out = _times(out, _expand_power(K, b, e, A)); end
        return out
    end
    ispow(u) ? _expand_power(K, base_exp(K, u)..., A) : Terms(Monomial([_atom!(A, u) => 1]) => big(1) // 1)
end
function _expand_power(K, b, e, A)
    isexactnum(e) || return Terms(Monomial([_atom!(A, pow(K, b, e)) => 1]) => big(1) // 1)
    n = _num1(numval(e))
    if issum(b) && isinteger(n) && 0 < n <= 50
        p = _expand(K, b, A)
        out = _constant(1)
        for _ in 1:Int(n); out = _times(out, p); end
        return out
    end
    isnum(b) && return Terms(Monomial([_atom!(A, pow(K, b, e)) => 1]) => big(1) // 1)
    Terms(Monomial([_atom!(A, b) => n]) => big(1) // 1)
end
function _rebuild(K, d::Terms, A)
    ts = [mul(K, vcat([number(K, c)], [pow(K, A.list[i], number(K, e)) for (i, e) in m]))
          for (m, c) in sort!(collect(d); by = first)]
    add(K, ts)
end
"u with its products and positive integer powers of sums multiplied out"
expand(K::Kernel, u) = (A = Atoms(); _rebuild(K, _expand(K, u, A), A))

# ---- size and order

"the size of the expression tree, about as Mathematica's LeafCount"
function leafcount(K, u)
    isnum(u) && return isintnum(u) ? 1 : 3
    issum(u) && return 1 + sum(t -> leafcount(K, t), terms(K, u))
    if isprod(u) || ispow(u)
        ps = isprod(u) ? factorpairs(u) : (base_exp(K, u),)
        n = isprod(u) ? 1 + (isone(coef(u)) ? 0 : 1) : 0
        return n + sum(((b, e),) -> isonenum(e) ? leafcount(K, b) : 1 + leafcount(K, b) + leafcount(K, e), ps)
    end
    isfn(u) ? 1 + sum(a -> leafcount(K, a), fnargs(u); init = 0) : 1
end
# Simplify, of the exponents and coefficients in the rules: the smallest of u, u expanded and
# u in lowest terms
function simplify(K, u)
    (isnum(u) || isleaf(u)) && return u
    isazero(K, u) && return zero_(K)
    n = leafcount(K, u)
    try
        v = expand(K, u)
        m = leafcount(K, v)
        m < n && ((u, n) = (v, m))
    catch err
        err isa OSRError || rethrow()              # too large
    end
    if _hasdenominator(K, u)
        v = cancel(K, u)
        leafcount(K, v) < n && (u = v)
    end
    u
end
_hasdenominator(K, u) = issum(u) ? any(t -> _hasdenominator(K, t), terms(K, u)) :
    isprod(u) ? any(((b, e),) -> isintnum(e) && (numval(e) < 0 || _hasdenominator(K, b)), factorpairs(u)) :
    ispow(u) && ((b, e) = base_exp(K, u); isintnum(e) && (numval(e) < 0 || _hasdenominator(K, b)))
# RUBI's Simp[u, x]: a polynomial in x with its coefficients simplified
function simp(K, u, x)
    has(u, x) || return simplify(K, u)
    cs = polycoeffs(K, u, x)
    cs === nothing ? u : _poly(K, [simplify(K, c) for c in cs], x)
end
_poly(K, cs, x) = add(K, [mul(K, [c, pow(K, x, number(K, i - 1))]) for (i, c) in enumerate(cs) if !iszeronum(c)])

# ---- polynomials in x

"quotient and remainder of u by v, polynomials in x"
function divrem(K::Kernel, u, v, x)
    P, D = polycoeffs(K, u, x), polycoeffs(K, v, x)
    (P === nothing || D === nothing) && throw(OSRError("not polynomials"))
    R, m = map(c -> simplify(K, c), P), length(D) - 1
    n = length(R) - 1 - m
    n < 0 && return zero_(K), u
    lead = inv_(K, D[end])
    Q = Any[zero_(K) for _ in 0:n]
    for i in n+1:-1:1
        q = Q[i] = simplify(K, mul(K, [R[i+m], lead]))
        iszeronum(q) && continue
        for j in 1:m; R[i+j-1] = simplify(K, sub(K, R[i+j-1], mul(K, [q, D[j]]))); end
    end
    _poly(K, Q, x), _poly(K, R[1:m], x)
end
function derivative(K::Kernel, u, x)
    cs = polycoeffs(K, u, x)
    cs === nothing && throw(OSRError("D: not a polynomial"))
    _poly(K, [mul(K, [number(K, i), cs[i+1]]) for i in 1:length(cs)-1], x)
end

# the first term of a sum in about Mathematica's order (b c before a d: by the last
# variables), the same whatever order the package keeps
_termkey(K, t) = sort!([String(n) for n in leaves!(Set{Symbol}(), K, t)]; rev = true)
firstterm(K, u) = (ts = terms(K, u); ts[argmin(map(t -> _termkey(K, t), ts))])

# ---- values

# the real value of a constant expression, or nothing. One with variables is constant when it
# has the same value at two generic points: b/(b c' - a d') with c' = b c/(b c - a d) and
# d' = b d/(b c - a d) is 1, which decides between rules 31 and 32 of 1.1.1.2.
function realvalue(K, u)
    isnum(u) && return numval(u) isa Real ? numval(u) : nothing
    names = leaves!(Set{Symbol}(), K, u)
    try
        if !isempty(names)          # most are not constant: seen in Float64
            a, b = (value(K, u, _point(names, j), Float64) for j in 1:2)
            abs(a - b) > 1e-6 * (1 + abs(a)) && return nothing
        end
        setprecision(BigFloat, 256) do
            a, b = (value(K, u, _point(names, j), BigFloat) for j in 1:2)
            tol = big(10.0)^-40 * (1 + abs(a))
            isfinite(a) && abs(a - b) < tol && abs(imag(a)) < tol || return nothing
            # 0 computed is 1e-77 or so, which is not greater than 0
            r = rationalize(BigInt, real(a); tol)
            denominator(r) < 10^12 ? r : real(a)
        end
    catch err
        err isa InterruptException && rethrow()
        nothing
    end
end

# ---- sums of powers of linear functions

# u as c P(x) Π (a_i + b_i x)^k_i, P a polynomial: (c, [(a, b, k)...], [(a, b, k)...], P's
# coefficients), the second list the powers with k a positive integer; or nothing.
function linear_powers(K, u, x)
    c, ls, ps, P = one_(K), Tuple{Any,Any,Any}[], Tuple{Any,Any,Any}[], [one_(K)]
    for (b, e) in (isprod(u) ? factorpairs(u) : (base_exp(K, u),))
        has(e, x) && return nothing
        if !has(b, x)
            c = mul(K, [c, pow(K, b, e)])
            continue
        end
        cs = polycoeffs(K, b, x)
        (cs === nothing || any(q -> has(q, x), cs)) && return nothing
        natural = isintnum(e) && 0 <= numval(e) <= 200
        if length(cs) == 2
            push!(natural ? ps : ls, (cs[1], cs[2], e))
        elseif natural
            for _ in 1:Int(numval(e)); P = _polymul(K, P, cs); end
        else
            return nothing
        end
    end
    isprod(u) && (c = mul(K, [number(K, coef(u)), c]))
    c, ls, ps, P
end
# the binomial coefficient n (n - 1) ... (n - j + 1)/j!, n a number
_binom(n, j) = prod((n - i for i in 0:j-1); init = big(1) // 1) // factorial(big(j))
_linear(K, a, b, x) = add(K, [a, mul(K, [b, x])])

# u as a sum of terms c (a + b x)^k: RUBI's ExpandIntegrand for products of powers of linear
# functions and polynomials; or nothing.
#
# With y = c + d x, a + b x is α + β y, α = (a d - b c)/d and β = b/d, and (a + b x)^m is
# Σ binomial(m, j) α^(m - j) β^j y^j: for m a natural number that is all of it, and the first
# terms give the partial fractions at y = 0.
function expand_linear(K, u, x)
    p = linear_powers(K, u, x)
    p === nothing && return nothing
    c, ls, ps, P = p
    # in powers of one linear function: the one whose exponent is not natural, or else that
    # of the highest power, when the terms are then fewer: x (a + b x) (c + d x)^16 has three
    at = length(ls) == 1 ? only(ls) :
        isempty(ls) && length(ps) >= 2 ? argmax(q -> numval(q[3]), ps) : nothing
    if isempty(ls) && at !== nothing
        others = sum(q -> numval(q[3]), ps) - numval(at[3]) + length(P) - 1
        others <= (length(P) == 1 && length(ps) == 2 ? numval(at[3]) : numval(at[3]) - 1) || (at = nothing)
    end
    if at !== nothing
        a, b, k = at
        rest = filter(q -> q !== at, ps)
        isempty(rest) && length(P) == 1 && return nothing
        qs = _shift(K, P, a, b)
        for (a2, b2, k2) in rest
            n = Int(numval(k2)) + 1
            qs = _mulseries(K, qs, _linear_series(K, a2, b2, n - 1, a, b, n), length(qs) + n - 1)
        end
        l = _linear(K, a, b, x)
        return [mul(K, [c, q, pow(K, l, add(K, [k, number(K, i - 1)]))]) for (i, q) in enumerate(qs) if !isazero(K, q)]
    end
    for (a, b, k) in ps, _ in 1:Int(numval(k)); P = _polymul(K, P, [a, b]); end
    if isempty(ls)
        length(P) == 1 && return nothing
        return [mul(K, [c, simplify(K, q), pow(K, x, number(K, i - 1))]) for (i, q) in enumerate(P) if !isazero(K, q)]
    end
    if !all(l -> isintnum(l[3]), ls)
        # the rational part expanded, each term times the powers that are not integers; with one
        # such, its polynomial part in powers of that
        ws = filter(l -> !isintnum(l[3]), ls)
        w = mul(K, [c; [pow(K, _linear(K, a, b, x), k) for (a, b, k) in ws]])
        r = mul(K, [[pow(K, _linear(K, a, b, x), k) for (a, b, k) in vcat(ps, filter(l -> isintnum(l[3]), ls))]; _poly(K, p[4], x)])
        has(r, x) || return nothing
        ts = expand_linear(K, r, x)
        ts === nothing && (ts = [r])
        length(ws) == 1 || return [mul(K, [t, w]) for t in ts]
        q = filter(t -> polycoeffs(K, t, x) !== nothing, ts)
        out = [mul(K, [t, w]) for t in ts if polycoeffs(K, t, x) === nothing]
        return isempty(q) ? out : vcat(out, something(expand_linear(K, mul(K, [add(K, q), w]), x), [mul(K, [add(K, q), w])]))
    end
    # partial fractions: at each linear function's zero, and the polynomial part
    P0 = p[4]
    out = Any[]
    for (i, (a, b, k)) in enumerate(ls)
        n = -Int(numval(k))
        s = _shift(K, P0, a, b)
        length(s) > n && resize!(s, n)
        for (a2, b2, k2) in vcat(ls[1:i-1], ls[i+1:end], ps)
            s = _mulseries(K, s, _linear_series(K, a2, b2, Int(numval(k2)), a, b, n), n)
        end
        l = _linear(K, a, b, x)
        for (r, q) in enumerate(s)
            isazero(K, q) || push!(out, mul(K, [c, q, pow(K, l, number(K, r - 1 - n))]))
        end
    end
    m = sum(l -> -Int(numval(l[3])), ls)
    length(P) - 1 >= m || return out
    # the quotient of P by the product of the denominators
    v = mul(K, [pow(K, _linear(K, a, b, x), neg(K, k)) for (a, b, k) in ls])
    q, _ = divrem(K, _poly(K, P, x), v, x)
    append!(out, [mul(K, [c, t]) for t in terms(K, q)])
end
# α, β of a + b x = α + β y, y = c + d x
_alphabeta(K, a, b, c, d) = (di = inv_(K, d);
    (mul(K, [sub(K, mul(K, [a, d]), mul(K, [b, c])), di]), mul(K, [b, di])))
# (a + b x)^k's first n coefficients in y = c + d x
function _linear_series(K, a, b, k::Int, c, d, n)
    α, β = _alphabeta(K, a, b, c, d)
    zero = isazero(K, α)                 # a multiple of y
    zero && k < 0 && throw(OSRError("one linear function twice"))
    [zero && j != k || k >= 0 && j > k ? zero_(K) :
     mul(K, [number(K, _binom(k, j)), pow(K, α, number(K, k - j)), pow(K, β, number(K, j))]) for j in 0:n-1]
end
# the polynomial with coefficients P in x, in powers of y = a + b x
function _shift(K, P, a, b)
    length(P) == 1 && return copy(P)
    # x = (y - a)/b: Horner
    X1 = [neg(K, mul(K, [a, inv_(K, b)])), inv_(K, b)]
    out = [P[end]]
    for i in length(P)-1:-1:1
        out = _polymul(K, out, X1)
        out[1] = add(K, [out[1], P[i]])
    end
    map(q -> simplify(K, q), out)
end
function _mulseries(K, a, b, n)
    [add(K, [mul(K, [a[i], b[k-i+1]]) for i in 1:k if i <= length(a) && k - i + 1 <= length(b)])
     for k in 1:min(n, length(a) + length(b) - 1)]
end

"RUBI's ExpandIntegrand[u, x], for what `expand_linear` and expansion do; otherwise an error"
function expand_integrand(K, u, x)
    ts = expand_linear(K, u, x)
    ts === nothing || length(ts) < 2 || return add(K, ts)
    v = expand(K, u)
    issum(v) ? v : throw(OSRError("ExpandIntegrand: not done"))
end

# ---- the form the patterns expect

# Exponents simplified, and in each sum that is a polynomial in x with two terms of one degree, a x + b x + c, the terms
# collected, (a + b) x + c. (Some packages do it themselves.)
function collect_sums(K, u, x)
    has(u, x) || return u
    if issum(u)
        ds = [_degree(K, t, x) for t in terms(K, u)]
        any(isnothing, ds) && return add(K, [collect_sums(K, t, x) for t in terms(K, u)])
        allunique(ds) && return u
        cs = polycoeffs(K, u, x)
        cs === nothing && return u
        return add(K, [mul(K, [c, pow(K, x, number(K, i - 1))]) for (i, c) in enumerate(cs)])
    end
    # exponents simplified: (c + d x)^(1 - 2(1 + n) + 2n) is (c + d x)^-1, and the rules' guards
    # look for the integer
    s(w) = has(w, x) ? collect_sums(K, w, x) : issum(w) ? simplify(K, w) : w
    isprod(u) && return mul(K, vcat([number(K, coef(u))], [pow(K, has(b, x) ? s(b) : b, s(e)) for (b, e) in factorpairs(u)]))
    ispow(u) && return ((b, e) = base_exp(K, u); pow(K, has(b, x) ? s(b) : b, s(e)))
    isfn(u) ? fncall(K, fnname(u), map(a -> has(a, x) ? s(a) : a, fnargs(u))) : u
end
# d when t is c x^d, c free of x; -1 for a term to be multiplied out, nothing for another
function _degree(K, t, x)
    has(t, x) || return 0
    isequal(t, x) && return 1
    for (b, e) in (isprod(t) ? factorpairs(t) : (base_exp(K, t),))
        has(b, x) || has(e, x) || continue
        isequal(b, x) && isintnum(e) && numval(e) > 0 && return Int(numval(e))
        return nothing
    end
end
