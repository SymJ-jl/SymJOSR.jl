# What a symbolic package supplies. `K <: Kernel` is a (singleton) type naming it.
#
# Building (exact: numbers are Julia integers and rationals, and stay so)
#
#     number(K, v)            the expression of a Julia number
#     intvar(K)               the variable the rules integrate in
#     symbol(K, name)         a variable
#     constant(K, name)       :Pi, :E, :I
#     add(K, xs)  mul(K, xs)  sum and product of a vector of expressions
#     pow(K, a, b)            a^b; a DivideError for a negative power of 0
#     fncall(K, name, args)   the function of a Julia name (:log, :sin, ...)
#
# Looking (the names of SymJOSR's access.jl). An expression is a number, a leaf, a sum, a
# product, a power or a function call, whatever the package stores: 1/x is the power x^-1,
# sqrt(x) is x^(1//2), exp(x) is E^x, and a/b the product a * b^-1.
#
#     isnum issym issum isprod ispow isfn
#     numval(u)               a number's value, a Julia number
#     terms(K, u)             the terms of a sum, as expressions; [u] for anything else
#     coef(u), factorpairs(u) a product's number and its (base, exponent) pairs
#     base_exp(K, u)          (base, exponent) of a power; (u, 1) for anything else
#     fnname(u), fnargs(u)
#     symname(u)              a leaf's name
#     has(u, x)               x occurs in u
#
# Matching
#
#     compile_pattern(K, p, free)   the OSR pattern p, compiled; free: the slots FreeQ of x
#     prepare(K, u)                 u in the form the matcher wants, made once per integrand
#     foreachmatch(f, K, P, s)      f(bindings) for each match of P with s = prepare(K, u),
#                                   until f returns something other than nothing: that, or
#                                   nothing. Bindings are a Dict{Symbol,Any}. f may start
#                                   other matches, with P too (rules recurse).

#
# Algebra: the package's own, not written again here
#
#     cancel(K, u)            u over a common denominator, in lowest terms
#     gcd(K, u, v)            a greatest common divisor of polynomials
#
# and with defaults here, to be replaced where the package does better (algebra.jl)
#
#     factor(K, u)            u factored; the default is u
#     expand(K, u)            products and powers of sums multiplied out
#     divrem(K, u, v, x)      quotient and remainder of polynomials in x
#     derivative(K, u, x)     the default is for polynomials in x
#
#     splits_powers(K)        the matcher may take b^2 as b * b

#
# What a package may add to the integration, all with defaults that add nothing
#
#     pattern_form(K, p)            the form of an OSR pattern compile_pattern takes; the default
#                                   is normal_pattern(p), patterns.jl
#     rule_index(K, rules), subject(K, index, u), may_match(K, index, i, s)
#                                   which rules can match u, without the matcher: driver.jl
#     rule_info(K, rule)            what bindings(K, rule, env) needs, kept with the rule
#     bindings(K, rule, env)        a match's bindings, completed, or nothing to reject it
#     normal_integrand(K, u)        u as the rules expect it
#     before_rules(K, st, u, depth) an antiderivative without the rules, or nothing
#     after_rules(K, st, u, depth)  one when no rule gives it, or nothing. Both can call
#                                   int(st, v, depth + 1).
#     keeps_partial(K)              whether an integral no rule gives is kept, as Int[u, x], for
#                                   others to cancel: partial.jl. The default is false.
#     tidy(K, v)                    the answer, as it is shown
#     time_limited(f, K, seconds), timed_out(K, err)
#                                   the package's own computations under the time limit
#     deadline(K, timeout)          time() at which an integration started now stops
#     with_state(f, K, st)          f() with the integration's State where the package's own
#                                   functions can find it
#     surely_has(K, u, x)           functions2.jl
# and heads of its own: head_function, special_head, atom, apply_head in osr.jl

abstract type Kernel end

for f in (:number, :intvar, :symbol, :constant, :add, :mul, :pow, :fncall,
          :isnum, :issym, :issum, :isprod, :ispow, :isfn, :numval, :terms, :coef, :factorpairs,
          :base_exp, :fnname, :fnargs, :symname, :has, :compile_pattern, :prepare, :foreachmatch, :cancel)
    @eval function $f end
end

function gcd end                              # (not Base's)
factor(K::Kernel, u) = u
splits_powers(::Kernel) = false

pattern_form(::Kernel, p) = normal_pattern(p)
rule_info(::Kernel, rule) = nothing
bindings(::Kernel, rule, env) = env
normal_integrand(K::Kernel, u) = collect_sums(K, u, intvar(K))
before_rules(::Kernel, st, u, depth) = nothing
after_rules(::Kernel, st, u, depth) = nothing
tidy(::Kernel, v) = v
keeps_partial(::Kernel) = false
time_limited(f, ::Kernel, seconds) = f()
deadline(::Kernel, timeout) = time() + timeout
with_state(f, ::Kernel, st) = f()
timed_out(::Kernel, err) = err isa TimedOut

# ---- what follows from these

zero_(K) = number(K, 0)
one_(K) = number(K, 1)
expr(K, v) = v isa Number && !_isexpr(K, v) ? number(K, v) : v
_isexpr(K, v) = v isa typeof(intvar(K))       # (some packages' expressions are Numbers)
neg(K, u) = mul(K, [number(K, -1), u])
sub(K, u, v) = add(K, [u, neg(K, v)])
inv_(K, u) = pow(K, u, number(K, -1))
isfn(u, name::Symbol) = isfn(u) && fnname(u) === name

isexactnum(u) = isnum(u) && numval(u) isa Union{Integer,Rational}
isintnum(u) = isexactnum(u) && isinteger(numval(u))
isleaf(u) = !(isnum(u) || issum(u) || isprod(u) || ispow(u) || isfn(u))
isonenum(u) = isnum(u) && isone(numval(u))
iszeronum(u) = isnum(u) && iszero(numval(u))

# a product's factors as expressions, the number first; [u] for anything else
function factors(K, u)
    isprod(u) || return [u]
    fs = [pow(K, b, e) for (b, e) in factorpairs(u)]
    isone(coef(u)) ? fs : pushfirst!(fs, number(K, coef(u)))
end

# u rebuilt with x replaced by v
function subst(K, u, x, v)
    isequal(u, x) && return v
    has(u, x) || return u
    s(w) = subst(K, w, x, v)
    issum(u) && return add(K, map(s, terms(K, u)))
    isprod(u) && return mul(K, vcat([number(K, coef(u))], [pow(K, s(b), s(e)) for (b, e) in factorpairs(u)]))
    ispow(u) && return ((b, e) = base_exp(K, u); pow(K, s(b), s(e)))
    isfn(u) && return fncall(K, fnname(u), map(s, fnargs(u)))
    u
end

# the coefficients of u as a polynomial in x, lowest first; nothing when it is not one
function polycoeffs(K, u, x)
    has(u, x) || return [u]
    isequal(u, x) && return [zero_(K), one_(K)]
    if issum(u)
        out = [zero_(K)]
        for t in terms(K, u)
            c = polycoeffs(K, t, x)
            c === nothing && return nothing
            while length(out) < length(c); push!(out, zero_(K)); end
            for i in eachindex(c); out[i] = add(K, [out[i], c[i]]); end
        end
        return _trim(K, out)
    end
    ps = isprod(u) ? factorpairs(u) : ispow(u) ? (base_exp(K, u),) : return nothing
    out = [isprod(u) ? number(K, coef(u)) : one_(K)]
    for (b, e) in ps
        if !has(b, x) && !has(e, x)
            f = pow(K, b, e)
            out = [mul(K, [c, f]) for c in out]
            continue
        end
        (isintnum(e) && 0 <= numval(e) <= 100) || return nothing
        c = polycoeffs(K, b, x)
        c === nothing && return nothing
        for _ in 1:Int(numval(e)); out = _polymul(K, out, c); end
    end
    _trim(K, out)
end
_polymul(K, a, b) = [add(K, [mul(K, [a[i], b[k-i+1]]) for i in max(1, k - length(b) + 1):min(k, length(a))])
                     for k in 1:length(a)+length(b)-1]
_trim(K, cs) = (while length(cs) > 1 && isazero(K, cs[end]); pop!(cs); end; cs)
