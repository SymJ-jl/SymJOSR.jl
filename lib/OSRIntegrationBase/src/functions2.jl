# RUBI's predicates and utilities that 1.1.1.2 and the files its results lead to use, after
# SymJOSR's (predicates.jl, structure.jl, utilities.jl), where the choices are explained.

# ---- order and sign

@osrfunc ILeQ(K, u, n) = isintnum(u) && numval(u) <= numval(n)
@osrfunc IGeQ(K, u, n) = isintnum(u) && numval(u) >= numval(n)
@osrfunc AtomQ(K, u) = !(u isa AbstractVector) && !(issum(u) || isprod(u) || ispow(u) || isfn(u))
@osrfunc SumQ(K, u) = issum(u)

function posq(K, u)
    if isempty(leaves!(Set{Symbol}(), K, u))
        v = value(K, u, Dict{Symbol,Any}(), Float64)
        return abs(real(v)) <= 1e-12 * max(1, abs(imag(v))) ? imag(v) > 0 : real(v) > 0
    end
    if ispow(u)
        b, e = base_exp(K, u)
        return isintnum(e) && isodd(numval(e)) ? posq(K, b) : true
    elseif isprod(u)
        fs = sort!([pow(K, b, e) for (b, e) in factorpairs(u)]; by = f -> _termkey(K, f))
        return isodd(count(f -> !posq(K, f), fs)) == (coef(u) isa Real && coef(u) < 0)
    elseif issum(u)
        ts = terms(K, u)
        i = findfirst(isnum, ts)
        return posq(K, i === nothing ? firstterm(K, u) : ts[i])
    end
    true
end
@osrfunc PosQ(K, u) = posq(K, u)
@osrfunc NegQ(K, u) = !isazero(K, u) && !posq(K, u)

function simplerq(K, u, v)
    isintnum(u) && isintnum(v) && return ((a, b) = (numval(u), numval(v)); abs(a) == abs(b) ? b < 0 : abs(a) < abs(b))
    isintnum(u) && return true
    isintnum(v) && return false
    if isexactnum(u) && isexactnum(v)
        a, b = numval(u), numval(v)
        return denominator(a) == denominator(b) ? abs(numerator(a)) < abs(numerator(b)) : denominator(a) < denominator(b)
    end
    isnum(u) || (!isnum(v) && leafcount(K, u) < leafcount(K, v))
end
@osrfunc SimplerQ(K, u, v) = simplerq(K, u, v)
function sumsimplerq(K, u, v)
    if isexactnum(u) && isexactnum(v)
        a, b = numval(u), numval(v)
        return b == 0 ? false : b > 0 ? a < -1 : a >= -b
    end
    ts, ws = terms(K, expand(K, u)), terms(K, expand(K, v))
    cancels(t, w) = begin
        r = iszeronum(w) ? w : mul(K, [t, inv_(K, w)])
        isexactnum(r) || return false
        q = numval(r)
        q < -1 // 2 || (q == -1 // 2 && (isnum(t) ? numval(t) < 0 : isprod(t) && coef(t) < 0))
    end
    all(w -> (length(ws) > 1 && isexactnum(w)) || any(t -> cancels(t, w), ts), ws)
end
@osrfunc SumSimplerQ(K, u, v) = sumsimplerq(K, u, v)

# (a + b x)^m (c + d x)^n is integrable without hypergeometric functions
_ints(ks...) = all(isinteger, ks)
function intlinearq(m, n)
    isintnum(m) && numval(m) > 0 && return true
    isintnum(n) && numval(n) > 0 && return true
    isexactnum(m) && isexactnum(n) || return false
    p, q = numval(m), numval(n)
    _ints(3p, 3q) || _ints(4p, 4q) || _ints(2p, 6q) || _ints(6p, 2q) || isinteger(p + q)
end
@osrfunc IntLinearQ(K, a, b, c, d, m, n, x) = intlinearq(m, n) ||
    (s = add(K, [m, n]); isintnum(s) && numval(s) < -1)

# ---- numbers

_number(u, what) = isexactnum(u) ? numval(u) : throw(OSRError("$what: not a number"))
@osrfunc Denominator(K, u) = number(K, denominator(_number(u, "Denominator")))
@osrfunc Numerator(K, u) = number(K, numerator(_number(u, "Numerator")))
# IntPart + FracPart is u; of a sum, term by term, of anything not a number, 0 and itself
intpart(K, u) = isexactnum(u) ? number(K, trunc(BigInt, numval(u))) :
    issum(u) ? add(K, [intpart(K, t) for t in terms(K, u)]) : zero_(K)
@osrfunc IntPart(K, u) = intpart(K, u)
@osrfunc IntegerPart(K, u) = intpart(K, u)
@osrfunc FractionalPart(K, u) = sub(K, u, intpart(K, u))
@osrfunc FracPart(K, u) = sub(K, u, intpart(K, u))

# Rt[u, n]: an nth root of u, factor by factor: (b c - a d)/b has (b c - a d)^(1/n) b^(-1/n),
# without the root of a product. The rules need q^n = u, and the same root for the same u in
# another form (1.1.1.3 #39), so u is simplified first.
function rt(K, u, n)
    u = simplify(K, u)
    isprod(u) || return pow(K, u, number(K, 1 // n))
    c = coef(u)
    s = c isa Real && c < 0 && isodd(n) ? -1 : 1
    mul(K, vcat([number(K, s), pow(K, number(K, s * c), number(K, 1 // n))],
        [pow(K, b, mul(K, [e, number(K, 1 // n)])) for (b, e) in factorpairs(u)]))
end
@osrfunc Rt(K, u, n) = rt(K, u, Int(_number(n, "Rt")))

# ---- form

@osrfunc Simp(K, u, x = intvar(K)) = simp(K, u, x)
@osrfunc Together(K, u) = cancel(K, u)
@osrfunc Cancel(K, u) = cancel(K, u)
@osrfunc Simplify(K, u) = simplify(K, u)
@osrfunc Expand(K, u, x...) = expand(K, u)
@osrfunc ExpandToSum(K, us...) = simp(K, length(us) == 3 ? mul(K, [us[1], us[2]]) : us[1], us[end])
# (ExpandIntegrand[u, v, x]: v expanded and each term times u)
@osrfunc ExpandIntegrand(K, u, x, y = nothing) = y === nothing ? expand_integrand(K, u, x) :
    add(K, [mul(K, [u, t]) for t in terms(K, expand_integrand(K, x, y))])

# ---- polynomials

function polyq(K, u, x, n = nothing)
    ispow(x) && throw(OSRError("PolyQ in a power"))
    cs = polycoeffs(K, u, x)
    (cs === nothing || any(c -> has(c, x), cs)) && return false
    n === nothing || length(cs) - 1 == numval(n)
end
FUNCS["PolyQ"] = FUNCS["PolynomialQ"] = polyq
FUNCS["Coeff"] = coefficient
@osrfunc PolynomialQuotient(K, u, v, x) = divrem(K, u, v, x)[1]
@osrfunc PolynomialRemainder(K, u, v, x) = divrem(K, u, v, x)[2]
@osrfunc D(K, u, x) = derivative(K, u, x)
@osrfunc QuadraticQ(K, u, x) = _all(v -> polyq(K, v, x, number(K, 2)), u)
@osrfunc Expon(K, u, x) = polyq(K, u, x) ? number(K, length(polycoeffs(K, u, x)) - 1) : throw(OSRError("Expon"))

# u written as a + b x, a and b x once each (LinearMatchQ)
function linearmatchq(K, u, x)
    ts = terms(K, u)
    nf = filter(t -> has(t, x), ts)
    length(nf) == 1 && isequal(nonfree_factors(K, nf[1], x), x)
end
@osrfunc LinearMatchQ(K, u, x) = _all(v -> linearmatchq(K, v, x), u)

# ---- special functions

FUNCTION_NAMES["Hypergeometric2F1"] = :_₂F₁
FUNCS["Hypergeometric2F1"] = (K, as...) -> fncall(K, :_₂F₁, collect(as))

for f in (:EllipticF, :EllipticE, :EllipticPi)
    FUNCTION_NAMES[String(f)] = f
    FUNCS[String(f)] = (K, as...) -> fncall(K, f, collect(as))
end
FUNCTION_NAMES["AppellF1"] = :appellf1
FUNCS["AppellF1"] = (K, as...) -> fncall(K, :appellf1, collect(as))

# ---- local values: With[{v = e, ...}, body], Module, and Condition[value, test] in a body

# A rule's result whose condition fails: a value, not an exception, for rules that try it for
# every way of matching their pattern (9.3 #9).
struct RuleFailed end

const _LOCALS = Threads.Atomic{Int}(0)
"a new variable, as Mathematica's x\$123"
fresh(K, n) = symbol(K, Symbol(n, "\$", Threads.atomic_add!(_LOCALS, 1) + 1))
function _with(as, c::Ctx, bare::Bool)
    env = copy(c.env)
    fq = _freeq_locals(as[2])
    for b in args(as[1])            # the values see the rule's names, not each other
        if bare && b isa AbstractString
            env[Symbol(b)] = fresh(c.K, b)
            continue
        end
        (isapp(b) && head(b) == "Set" && b[2] isa AbstractString) || throw(OSRError("With: a local without a value"))
        n, e = b[2], b[3]
        # c = Simplify[e] with FreeQ[c, x] in the body's condition: not simplified when e's
        # values show that it is not (9.3 #26, for every way of matching its pattern)
        if n in fq && isapp(e) && head(e) == "Simplify" && length(e) == 2
            v = ev(e[2], c)
            surely_has(c.K, v, intvar(c.K)) && return RuleFailed()
            env[Symbol(n)] = head_function(c.K, "Simplify")(c.K, v)
        else
            env[Symbol(n)] = ev(e, c)
        end
    end
    ev(as[2], Ctx(c.K, env, c.state, c.depth, c.free))
end
"u's value depends on x, seen quickly; false when that takes work"
surely_has(K::Kernel, u, x) = false
# the names n with FreeQ[n, x] in the condition of body = Condition[v, cond]
function _freeq_locals(body)
    (isapp(body) && head(body) == "Condition" && length(body) == 3) || return String[]
    cs = isapp(body[3]) && head(body[3]) == "And" ? args(body[3]) : Any[body[3]]
    String[g[2] for g in cs if isapp(g) && head(g) == "FreeQ" && length(g) == 3 && g[2] isa AbstractString && g[3] == "x"]
end
SPECIAL["With"] = (as, c) -> _with(as, c, false)
SPECIAL["Module"] = (as, c) -> _with(as, c, true)
SPECIAL["Condition"] = (as, c) -> guards_hold(Any[as[2]], c) ? ev(as[1], c) : RuleFailed()
# in a Module's body: u = e; ...; v
SPECIAL["Set"] = (as, c) -> c.env[Symbol(as[1])] = ev(as[2], c)
SPECIAL["CompoundExpression"] = (as, c) -> (v = nothing; for a in as; v = ev(a, c); end; v)
# Sum[u, {k, lo, hi}], lo and hi integers. k may be a Module local, a variable already in values
# computed with it: it is replaced there too.
SPECIAL["Sum"] = function (as, c::Ctx)
    K, k = c.K, Symbol(as[2][2])
    lo, hi = ev(as[2][3], c), ev(as[2][4], c)
    (isintnum(lo) && isintnum(hi)) || throw(OSRError("Sum: bounds that are not integers"))
    old = get(c.env, k, nothing)
    add(K, map(Int(numval(lo)):Int(numval(hi))) do i
        v = ev(as[1], Ctx(K, merge(c.env, Dict{Symbol,Any}(k => number(K, i))), c.state, c.depth, c.free))
        old !== nothing && _isexpr(K, old) && isleaf(old) ? subst(K, v, old, number(K, i)) : v
    end)
end

# ---- integrals in results

# no antiderivative: this rule does not lead to one, and the next is tried
FUNCS["CannotIntegrate"] = FUNCS["Unintegrable"] = (K, u, x) -> throw(NotIntegrated())
SPECIAL["IntHide"] = SPECIAL["Int"]
# whether an integral, IntHide[u, x], was found
SPECIAL["IntegralFreeQ"] = (as, c) -> try
    !has_int(c.K, ev(as[1], c))
catch err
    err isa NotIntegrated || rethrow()
    false
end
SPECIAL["IntSum"] = SPECIAL["IntTerm"] = (as, c) ->
    add(c.K, map(t -> _integral(c, t), terms(c.K, ev(as[1], c))))
function _integral(c::Ctx, u)
    w = int(c.state, u, c.depth + 1)
    w === nothing || return w
    keeps_partial(c.K) && !c.state.cycled || throw(NotIntegrated())
    x = intvar(c.K)                              # (partial results are of u without its constants)
    mul(c.K, [free_factors(c.K, u, x), inert_int(c.K, normal_integrand(c.K, nonfree_factors(c.K, u, x)))])
end

# Block[{$ShowSteps = False, ...}, body]: the body. RUBI has it in 4.7.5 #72 alone, to try an
# integral. The trials of one integration have BLOCK_TIME seconds between them; one that runs
# past what is left fails, and so do those after it.
const BLOCK_TIME = Ref(5.0)
SPECIAL["Block"] = function (as, c::Ctx)
    st = c.state
    st === nothing && return ev(as[2], c)
    st.block_left > 0 || throw(NotIntegrated())
    old, t0, known = st.deadline, time(), copy(st.done)
    st.deadline = min(old, t0 + st.block_left)
    try
        time_limited(() -> ev(as[2], c), c.K, st.block_left)
    catch err
        timed_out(c.K, err) && time() < old || rethrow()
        st.done = known                          # (failures of an integral cut off are not failures)
        throw(NotIntegrated())
    finally
        st.deadline = old
        st.block_left -= time() - t0
    end
end

# MatchQ[u, pattern] and MatchQ[u, Condition[pattern, test]]. A name in the pattern that the
# rule binds stands for its value, put in the pattern before it is compiled.
const _MATCHQ = IdDict{Any,Dict{Any,Any}}()
const _MATCHQ_LOCK = ReentrantLock()
_matchq_parts(p) = isapp(p) && head(p) == "Condition" ? (p[2], p[3]) : (p, nothing)
SPECIAL["MatchQ"] = function (as, c::Ctx)
    K = c.K
    p, test = _matchq_parts(as[2])
    vals = Dict{String,Any}(n => ev(n, c) for n in _outer_names(K, p))
    P = @lock _MATCHQ_LOCK begin
        ps = get!(() -> Dict{Any,Any}(), _MATCHQ, p)
        length(ps) > 1000 && empty!(ps)
        get!(() -> compile_pattern(K, pattern_form(K, _with_values(p, vals)), Set{Symbol}()), ps, (K, sort!(collect(vals); by = first)))
    end
    foreachmatch(K, P, prepare(K, expr(K, ev(as[1], c)))) do env
        (test === nothing || guards_hold(Any[test], Ctx(K, merge(c.env, env), c.state, c.depth, c.free))) || nothing
    end === true
end

# ---- other names for the same, and simple ones that the quadratic and binomial files use

for (a, b) in ("Greater" => "GtQ", "Less" => "LtQ", "GreaterEqual" => "GeQ", "LessEqual" => "LeQ", "Equal" => "EqQ",
               "Unequal" => "NeQ", "Numer" => "Numerator", "Denom" => "Denominator")
    FUNCS[a] = FUNCS[b]
end
@osrfunc Star(K, u, v) = mul(K, [u, v])
@osrfunc Dist(K, u, v, x...) = mul(K, [u, v])
@osrfunc OddQ(K, u) = isintnum(u) && isodd(numval(u))
@osrfunc EvenQ(K, u) = isintnum(u) && iseven(numval(u))

# (c x)^m (a + b x^n)^p is integrable without hypergeometric functions (1.1.3.2's form)
@osrfunc function IntBinomialQ(K, as...)
    length(as) == 7 || throw(OSRError("IntBinomialQ: this form"))
    n, m, p = as[4:6]
    isintnum(p) && numval(p) > 0 && return true
    isexactnum(n) && isexactnum(m) && isexactnum(p) || return false
    n, m, p = numval(n), numval(m), numval(p)
    _ints(n, 2p) || isinteger((m + 1) // n + p) || ((n == 2 || n == 4) && _ints(2m, 4p)) ||
        (n == 2 && isinteger(6p) && (isinteger(m) || isinteger(m - p)))
end

# ---- how simple a square root is (the elliptic integrals choose a form by it)

fractionalfactor(K, u) = isnum(u) ? !(numval(u) isa Real) : (isprod(u) || ispow(u)) &&
    any(((b, e),) -> (isexactnum(e) && !isintnum(e)) || fractionalfactor(K, b), isprod(u) ? factorpairs(u) : (base_exp(K, u),))
@osrfunc FractionalPowerFactorQ(K, u) = fractionalfactor(K, u)
@osrfunc NiceSqrtQ(K, u) = isexactnum(u) ? numval(u) > 0 : !fractionalfactor(K, rt(K, u, 2))
function simplersqrtq(K, u, v)
    neg0(a) = (r = realvalue(K, a); r !== nothing && r < 0)
    neg0(u) == neg0(v) || return neg0(v)
    su, sv = rt(K, u, 2), rt(K, v, 2)
    for simple in (isintnum, isexactnum)
        simple(su) && return !simple(sv) || numval(su) < numval(sv)
        simple(sv) && return false
    end
    posq(K, u) == posq(K, v) || return posq(K, u)
    a, b = leafcount(K, su), leafcount(K, sv)
    a == b ? isless(_termkey(K, su), _termkey(K, sv)) : a < b    # (Mathematica: its order of expressions)
end
@osrfunc SimplerSqrtQ(K, u, v) = simplersqrtq(K, u, v)
@osrfunc LeafCount(K, u) = number(K, leafcount(K, u))

# (d + e x)^m (a + b x + c x^2)^p is integrable without Appell functions
@osrfunc function IntQuadraticQ(K, a, b, c, d, e, m, p, x)
    (isintnum(p) || (isintnum(m) && numval(m) > 0)) && return true
    isexactnum(m) && isexactnum(p) || return false
    m, p = numval(m), numval(p)
    (_ints(2m, 2p) || _ints(m, 4p)) && return true
    _ints(m, p + 1 // 3) || return false
    n(k, us...) = mul(K, [number(K, k), us...])
    q = add(K, [n(1, c, c, d, d), n(-1, b, c, d, e)])
    isazero(K, add(K, [q, n(1, b, b, e, e), n(-3, a, c, e, e)])) ||
        isazero(K, add(K, [q, n(-2, b, b, e, e), n(9, a, c, e, e)]))
end
# quotient + remainder/v
@osrfunc PolynomialDivide(K, u, v, x) = ((q, r) = divrem(K, u, v, x); add(K, [q, mul(K, [r, inv_(K, v)])]))
function monomialq(K, u, x)
    has(u, x) || return false
    w = nonfree_factors(K, u, x)
    isequal(w, x) || (ispow(w) && ((b, e) = base_exp(K, w); isequal(b, x) && !has(e, x)))
end
@osrfunc MonomialQ(K, u, x) = _all(v -> monomialq(K, v, x), u)
