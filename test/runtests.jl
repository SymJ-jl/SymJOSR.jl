# SymJ before Test: on Julia 1.12, with Test loaded first, compiling SymJ code (as
# building a pattern) runs for many minutes; in this order it takes seconds
using SymJ, SymJOSR
using SymJ: N, lambertw          # public, not exported
using Test

const S = SymJOSR
@syms x a b c d m

# d/dx F == f, numerically (as the test problems are checked: repeatable points, away
# from singularities such as a d = b c)
isantiderivative(F, f) = F !== nothing && S._verify(subs(F, x => S.X), subs(f, x => S.X))

@testset "patterns" begin
    @test S.pat("a_") == :(~a)
    @test S.pat("a.") == :(~!a)
    @test S.pat("x_") == S.XNAME
    p = SymJ.pattern(S.pat(Any["Power", Any["Add", "a.", Any["Multiply", "b.", "x_"]], "m."]))
    X = S.X
    @test match(p, X)[:b] == 1
    @test match(p, (2X + 3)^5)[:m] == 5
    @test match(p, c + d) === nothing     # as in Mathematica, the term b x is required
end

@testset "predicates" begin
    F = S.FUNCS
    X = S.X
    @test F["FreeQ"](Any[a, b], X)
    @test !F["FreeQ"](a * X, X)
    @test F["EqQ"](a * (b + c), a * b + a * c)
    @test F["IGtQ"](Sym(3), Sym(0)) && !F["IGtQ"](Sym(1) // 2, Sym(0))
    @test F["GtQ"](sqrt(Sym(2)), Sym(1)) && !F["GtQ"](a, Sym(0))
    @test F["PosQ"](Sym(2)) && !F["PosQ"](-a) && F["NegQ"](-Sym(3))
    @test F["LinearQ"](a + b * X, X) && !F["LinearQ"](X^2, X)
    @test F["PolyQ"](X^3 + a, X, Sym(3))
    # PolyQ[u, x^n]: a polynomial in x with only powers of x^n, as RUBI
    @test F["PolyQ"](3 + a * X^4, X^2) && !F["PolyQ"](3 + X^3, X^2)
    @test !F["PolyQ"]((1 + a * X) / (1 - a * X), X^2)
    @test F["PolyQ"](1 + X^m, X^m) && !F["PolyQ"](1 + X^m + X, X^m)
    @test F["SumSimplerQ"](Sym(-2), Sym(1)) == (-2 < -1)
    # as RUBI's N[Together[u]]: b/(b c' - a d') is 1 for the c', d' of 1.1.1.2 #32
    cc, dd = b * c / (b * c - a * d), b * d / (b * c - a * d)
    @test F["GtQ"](b / (b * cc - a * dd), Sym(0))
    # EqQ of rational expressions over a common denominator
    @test F["EqQ"]((a^2 - b^2) / (a - b), a + b) && !F["EqQ"](b * c - a * d, 0)
end

@testset "the parts of an expression" begin
    X = S.X
    kinds = (S.isnum, S.issym, S.issum, S.isprod, S.ispow, S.isfn)
    for (u, k) in (Sym(3) => S.isnum, X => S.issym, a + X => S.issum, 3X^2 => S.isprod, a / b => S.isprod,
                   X^2 => S.ispow, sqrt(X) => S.ispow, exp(X) => S.ispow, 1 / X => S.ispow, sin(X) => S.isfn)
        @test [f(u) for f in kinds] == [f === k for f in kinds]
    end
    @test S.isleaf(Sym(pi)) && S.isleaf(X) && S.isleaf(Sym(3)) && !S.isleaf(sin(X))
    @test S.base_exp(X^a) == (X, a) && S.base_exp(1 / X) == (X, -1) && S.base_exp(a + X) == (a + X, 1)
    @test S.isfn(sin(X), :sin) && S.isfn1(sin(X), (:sin, :cos)) && S.isfn1(sin(X), Dict(:sin => 1))
    @test !S.isfn(sin(X), :cos) && !S.isfn(X, :sin)
    @test S.fnname(sin(X)) === :sin && S.fnarg(sin(X)) == X
    u, v = 3a^2 * b / X, 2a - 5X + 7
    @test Sym(S.coef(u)) * prod(p^e for (p, e) in S.factorpairs(u)) == u
    @test Set(S.allfactorpairs(u)) == Set([(a, Sym(2)), (b, Sym(1)), (X, Sym(-1))])
    @test S.allfactorpairs(X^2) == [(X, Sym(2))] && S.allfactorpairs(v) == [(v, Sym(1))]
    @test Sym(S.constterm(v)) + sum(Sym(k) * t for (t, k) in S.termpairs(v)) == v
    @test S.anychild(==(a), X^a) && !S.anychild(==(b), X^a) && S.allchild(S.issym, X^a)
    @test S.mapparts(p -> p == X ? b : p, a + X) == a + b
end

@testset "structural predicates" begin
    F = S.FUNCS
    X = S.X
    @test F["LinearMatchQ"](a + b * X, X) && F["LinearMatchQ"](X, X) && !F["LinearMatchQ"](a, X)
    @test !F["LinearMatchQ"](c * (a + b * X), X)          # syntactic, as RUBI's MatchQ
    @test F["LinearMatchQ"](Any[a + X, 2X], X)
    @test F["QuadraticMatchQ"](a + c * X^2, X) && !F["QuadraticMatchQ"](a + b * X, X)
    @test F["BinomialMatchQ"](a + b * X^m, X) && !F["BinomialMatchQ"](a + b * X + c * X^2, X)
    @test F["BinomialQ"](a + b / X^2, X) && F["BinomialQ"](a + b * X^3, X, Sym(3)) && !F["BinomialQ"](X^2 + X, X)
    @test !F["BinomialQ"]((X + 1) * (X^2 + 2), X)      # (a product without a constant factor)
    @test F["RationalFunctionQ"]((X + 1) / (X^2 + a), X) && !F["RationalFunctionQ"](sqrt(X), X)
    @test F["LinearPairQ"](2X + 2, X + 1, X)
    @test F["IntBinomialQ"](a, b, c, Sym(3), Sym(1 // 2), Sym(2), X)
    @test F["IntBinomialQ"](a, b, c, d, Sym(3), Sym(-1 // 3), Sym(1), X)
    @test !F["IntBinomialQ"](a, b, c, d, Sym(3), Sym(1 // 5), Sym(1 // 7), X)
    @test F["PolynomialQuotient"](1 - X^4, 1 + X + X^2 + X^3, X) == 1 - X
    @test F["PolynomialRemainder"](X^2 + 1, X + 1, X) == 2
    # trig: functions as values, and the forms RUBI's trig rules know
    @test F["TrigQ"](sin) && !F["TrigQ"](sinh) && F["HyperbolicQ"](cosh)
    @test F["InverseFunctionFreeQ"](log(a) * X, X) && !F["InverseFunctionFreeQ"](log(X) * X, X)
    @test F["KnownSineIntegrandQ"]((a + b * sin(c + d * X))^m, X)
    @test F["KnownSineIntegrandQ"](a + b * cos(X) + c * cos(X)^2, X)
    @test !F["KnownSineIntegrandQ"](X * sin(X), X) && !F["KnownSineIntegrandQ"](tan(X), X)
    @test F["KnownTangentIntegrandQ"](tan(X)^3, X)
    # MatchQ[u, Condition[pattern, test]] in constraints: some match passes the test,
    # with its bindings and the rule's (Not[MatchQ[Pq, x^m. u. /; IntegerQ[m]]])
    spec = Any["Condition", Any["Multiply", Any["Power", "x", "m."], "u."], Any["IntegerQ", "m"]]
    mq(u) = S.SPECIAL["MatchQ"](Any["Pq", spec], S.Ctx(Dict{Symbol,Any}(:Pq => u), 0))
    @test mq(X^2 * (1 + X)) && mq(3X^5) && !mq(1 + X) && !mq(sqrt(X) * (1 + X))
    spec2 = Any["Condition", Any["Power", "x", "n_"], Any["EqQ", "n", "k"]]
    @test S.SPECIAL["MatchQ"](Any["v", spec2], S.Ctx(Dict{Symbol,Any}(:v => X^3, :k => Sym(3)), 0))
    @test !S.SPECIAL["MatchQ"](Any["v", spec2], S.Ctx(Dict{Symbol,Any}(:v => X^3, :k => Sym(2)), 0))
    # SubstFor, FunctionOfQ (FunctionOfExpnQ) for v that is not a trig function
    @test F["SubstFor"](X^2, 3 + a * X^2 + c * X^4, X) == 3 + a * X + c * X^2
    @test F["SubstFor"](a + b * X, X, X) == (X - a) / b
    @test F["FunctionOfQ"](X^2, 1 + X^4, X) && !F["FunctionOfQ"](X^2, 1 + X^3, X)
    @test F["FunctionOfQ"](a + b * X, sqrt(a + b * X), X) && !F["FunctionOfQ"](a + b * X, X * sqrt(a + b * X), X)
    # trinomials, generalized binomials and trinomials, pseudo-binomials, division
    @test F["TrinomialQ"](a + b * X^2 + c * X^4, X) && !F["TrinomialQ"](a + b * X + c * X^2, X)
    @test F["TrinomialMatchQ"](a + b * X^3 + c * X^6, X)
    @test F["GeneralizedBinomialQ"](a * X^2 + b * X^5, X) && !F["GeneralizedBinomialQ"](a + b * X^5, X)
    @test !F["GeneralizedBinomialMatchQ"](a + b * X^3, X) && !F["GeneralizedTrinomialQ"](a + b * X + c * X^2, X)
    @test F["GeneralizedTrinomialDegree"](a * X + b * X^3 + c * X^5, X) == 2
    @test F["BinomialDegree"](a + b * X^3, X) == 3
    @test F["AlgebraicFunctionQ"](sqrt(X) + 1 / X, X) && !F["AlgebraicFunctionQ"](log(X), X)
    @test F["PseudoBinomialPairQ"](1 + (1 + X)^3, 5 + (1 + X)^3, X)
    @test F["PolynomialDivide"](X^3 + 1, X + 1, X) == X^2 - X + 1
    # P(x) (c + d x)^n as powers of c + d x (RUBI's ExpandLinearProduct)
    e = F["ExpandIntegrand"](X^3 * sqrt(a + b * X), X)
    @test e.kind == SymJ.ADD && iszero(simplify(e - X^3 * sqrt(a + b * X)))
end

# the rules come from SYMJOSR_INTEGRATION_DIR or a download
@testset "With and Condition" begin
    # With[{v = e, …}, body]: the values see the rule's names, all at once
    c = S.Ctx(Dict{Symbol,Any}(:a => Sym(2)), 0)
    L(bs...) = Any["List", (Any["Set", n, e] for (n, e) in bs)...]
    @test S.ev(Any["With", L("b" => Any["Multiply", "a", 3]), Any["Add", "a", "b"]], c) == 8
    @test S.ev(Any["With", L("a" => 5, "b" => "a"), "b"], c) == 2
    @test S.ev(Any["With", L("b" => 3), Any["With", L("d" => "b"), "d"]], c) == 3
    # Condition[value, test]: the rule fails when the test does not hold
    @test S.ev(Any["Condition", 1, Any["EqQ", "a", 2]], c) == 1
    @test S.ev(Any["Condition", 1, Any["EqQ", "a", 3]], c) === S.RULE_FAILED
    @test S.ev(Any["With", L("b" => 3), Any["Condition", "b", Any["EqQ", "a", 3]]], c) === S.RULE_FAILED
    # the locals are known names in the body; a Module local without a value is not
    @test isempty(S._unknown!(Set{String}(), Any["With", L("v" => "a"), "v"], Set(["a"])))
    @test !isempty(S._unknown!(Set{String}(), Any["With", L("v" => "a"), "w"], Set(["a"])))
    @test !isempty(S._unknown!(Set{String}(), Any["With", Any["List", "v"], "v"], Set(["a"])))
    # Module: a local without a value is a new symbol; Set and CompoundExpression in its
    # body; Sum over a local
    @test isempty(S._unknown!(Set{String}(), Any["Module", Any["List", "v"], "v"], Set(["a"])))
    v = S.ev(Any["Module", Any["List", "v"], "v"], c)
    @test v isa Sym && v.kind == SymJ.SYMBOL && !isequal(v, S.ev(Any["Module", Any["List", "v"], "v"], c))
    @test S.ev(Any["Module", Any["List", "u"], Any["CompoundExpression", Any["Set", "u", Any["Add", "a", 1]], Any["Multiply", "u", "u"]]], c) == 9
    @test S.ev(Any["Module", Any["List", "k"], Any["Sum", Any["Power", "k", 2], Any["List", "k", 1, "a"]]], c) == 5
    @test isempty(S._unknown!(Set{String}(), Any["Sum", "k", Any["List", "k", 0, "a"]], Set(["a"])))
    F = S.FUNCS
    X = S.X
    @test isequal(F["ReplaceAll"](X^2 + a, X => X - b), (X - b)^2 + a)
    @test isequal(F["ReplaceAll"](X + a, [a => b]), X + b)
    @test F["Part"](Any[a, b], Sym(2)) === b
    @test F["MemberQ"](Any[S.FuncName("sin"), S.FuncName("cos")], cos) && !F["MemberQ"](Any[S.FuncName("sin")], tan)
    @test F["NonsumQ"](a * X) && !F["NonsumQ"](a + X)
    @test F["GCD"](Sym(4), Sym(6)) == 2 && F["GCD"](Sym(1//2), Sym(3//4)) == 1//4
    @test isequal(F["DerivativeDivides"](X^2 + 1, 3 * X, X), Sym(3//2))
    @test F["DerivativeDivides"](X^2 + 1, X^2, X) === false && F["DerivativeDivides"](a * X, Sym(1), X) === false
    @test isequal(F["DerivativeDivides"](sin(X), 2 * cos(X), X), Sym(2)) && F["DerivativeDivides"](sin(X), sin(X), X) === false
    # EasyDQ: functions of easy arguments, sums, one nonfree factor and a power of x (RUBI's
    # EasyDQ[u_.*x_^m_., x] := EasyDQ[u, x]); not sin(x)*cos(x)
    @test F["EasyDQ"](sin(a + b * X), X) && F["EasyDQ"](a * X^2 + sqrt(X), X) && F["EasyDQ"](X * sin(X), X) && !F["EasyDQ"](sin(X) * cos(X), X)
    # EqQ: the numeric test before simplify rejects only what is not equal
    @test F["EqQ"](sin(X)^2 + cos(X)^2, 1) && !F["EqQ"](sin(X), cos(X)) && F["EqQ"](sqrt(a)^2, a)
    # a constant integrand, without a rule for it
    @test S.integrate(a * b, x) == a * b * x
    F = S.FUNCS["InverseFunctionQ"]
    @test F(log(x)) && F(asinh(x)) && !F(sin(x)) && !F(x)
end

@testset "integration" begin
    R = S.load_rules()
    @test length(R.rules) > 4000
    # the host rules' keys are rule files' names (with /, on Windows too)
    @test all(in(S.rule_files()), keys(S.HOST_MISSING))
    for f in (x^2, (a + b * x)^3, 1 / (a + b * x), (a + b * x)^m, sqrt(a + b * x),
              1 / ((a + b * x) * (c + d * x)), x * (a + b * x)^5)
        @test isantiderivative(S.integrate(f, x; rules = R), f)
    end
    # reached a cycle at MAXDEPTH: a step that hands an integrand back is now rejected,
    # and another rule applies (1.1.1.2 #399)
    f = x^2 / (a + b * x)^(1 // 3)
    @test isantiderivative(S.integrate(f, x; rules = R), f)
    # looped through 1.1.1.2 #32 until the timeout (1.1.1.2 #1514)
    f = (a + b * x)^(7 // 2) * sqrt(c + d * x)
    @test isantiderivative(S.integrate(f, x; rules = R), f)
    r = S.integrate((a + b * x)^3, x; rules = R, trace = true)
    @test !isempty(r.steps)
    # x^m (c x)^n: SymJ writes (c x)^(-7/2) as c^-3 x^-3 (c x)^(-1/2), so RUBI's 1.4.1 rule
    # for it came back to the same integrand (4.1.0 #192)
    for f in (1 / (sqrt(c * x) * x^3), x^2 * (c * x)^(1 // 3), sqrt(c * x) / x^(3 // 2))
        @test isantiderivative(S.integrate(f, x; rules = R), f)
    end
end

@testset "trig and hyperbolic" begin
    R = S.load_rules()
    # cos as sin(+ π/2), hyperbolic functions as trig of imaginary arguments (RUBI's
    # DeactivateTrig, 4.1.0.1 #1, which OSR does not have)
    for f in (cos(x), x * cos(x), sec(x)^2, cot(x), sinh(x), cosh(x)^2, x * sinh(x), 1 / cosh(x), tanh(x),
              # ActivateTrig in a part of 4.3.7 #15's result shifted cot back (4.4.0 #25)
              sqrt(a * cot(x)^2) * cot(x)^2)
        @test isantiderivative(S.integrate(f, x; rules = R), f)
    end
    @test S.integrate(x * sinh(x), x; rules = R) == x * cosh(x) - sinh(x)    # back in hyperbolic form
    # RUBI's 4.5.2.1 csc rule (Cos for Csc in its result), corrected
    f = a^2 * sqrt(a * sec(x)^2) * sec(x)^4
    @test isantiderivative(S.integrate(f, x; rules = R), f)
end

@testset "exponentials" begin
    R = S.load_rules()
    X = S.X
    # rules with SubstFor: P(x^n) (a + b x^n)^p as a function of x^n; ProductLog (8.9)
    for f in (x^5 * sqrt(a + b * x^3), lambertw(x))
        @test isantiderivative(S.integrate(f, x; rules = R), f)
    end
    # by parts (2.1, guarded by !TrueQ[$UseGamma]), not the incomplete gamma
    @test S.integrate(x * exp(x), x; rules = R) == x * exp(x) - exp(x)
    # e^x sinh(x): exponentials that cancel (ExpandTrigToExp)
    @test isantiderivative(S.integrate(exp(x) * sinh(x), x; rules = R), exp(x) * sinh(x))
    # the substitution v = e^(d x) (RUBI 2.3's last rule, which OSR does not have)
    @test S.integrate(1 / (exp(x) + 1), x; rules = R) == x - log(exp(x) + 1)
    for f in (1 / (a + b * exp(c + d * x)), 1 / (exp(x) + exp(-x)), 1 / (a + b * exp(x))^2)
        @test isantiderivative(S.integrate(f, x; rules = R), f)
    end
    F = S.FUNCS
    @test F["FunctionOfExponentialQ"](1 / (a + b * exp(X)), X) && !F["FunctionOfExponentialQ"](X * exp(X), X)
    @test !F["FunctionOfExponentialQ"](2^X + exp(X), X)
end

@testset "special functions" begin
    A(n, as...) = SymJ.apply_function(n, Sym[Sym.(as)...])
    # RUBI's PolyLog is SymJ's li (log(t)/(t + 1), Apostol #156, has a Li₂ answer)
    @test S.FUNCTION_NAMES["PolyLog"] === :li
    F = S.integrate(log(x) / (x + 1), x)
    @test F !== nothing && S._verify(subs(F, x => S.X), log(S.X) / (S.X + 1))
    # registered here: values and derivatives
    @test abs(N(A(:EllipticF, SymJ.PI / 2, 1 // 2)) - 1.8540746773013719) < 1e-10
    @test abs(N(A(:EllipticE, 1 // 2)) - 1.3506438810476755) < 1e-10
    @test abs(N(A(:sinhint, 1)) - 1.0572508753757286) < 1e-10
    @test abs(N(A(:logint, 2)) - 1.045163780117493) < 1e-10
    @test iszero(simplify(diff(A(:EllipticE, x, a), x) - sqrt(1 - a * sin(x)^2)))
    @test iszero(simplify(diff(A(:coshint, x), x) - cosh(x) / x))
end

@testset "Shi and Chi at complex arguments" begin
    # against their series, Shi(z) = Σ z^n/(n n!) over odd n, Chi(z) = γ + log z + the even ones
    series_sum(z, odd) = sum(z^n / (n * factorial(big(n))) for n in (odd ? 1 : 2):2:121)
    for z in (0.5 + 0.7im, -0.5 - 0.7im, 0.3 - 1.2im, -2.0 + 0.1im, 5.0 + 9.0im, 1e-3 + 1e-3im, 3.0im, -0.8 + 0.0im)
        zb = Complex{BigFloat}(z)
        shi, chi = series_sum(zb, true), Base.MathConstants.eulergamma + log(zb) + series_sum(zb, false)
        @test abs(S._shi(z) - shi) <= 1e-13 * abs(shi)
        @test abs(S._chi(z) - chi) <= 1e-13 * abs(chi)
    end
    @test S._shi(0.8) ≈ 0.8 + 0.8^3 / 18 + 0.8^5 / 600 + 0.8^7 / 35280 rtol = 1e-6
    @test abs(N(SymJ.apply_function(:coshint, Sym[Sym(2)])) - S._chi(2.0)) < 1e-15 && abs(S._chi(2.0) - 2.4526669226469147) < 1e-13
    # 7.1.5 #318: its answer has Shi and Chi of a + b asinh(d x^2 + i) over 2b
    u = 1 / (a + b * asinh(d * S.X^2 + im))
    @test first(S._check(u, S.load_rules(), 30.0)) === :verified
end

@testset "elliptic integrals past the branch point, m sin(φ)^2 > 1" begin
    num(e) = ComplexF64(S._num(S._s(e), true))
    A(n, as...) = num(SymJ.apply_function(n, Sym[Sym.(as)...]))
    # E(2) and K(2) = (K(1/2) - i K(1/2))/sqrt(2)
    @test A(:EllipticE, 2) ≈ 0.5990701173677961 * (1 + im) && A(:EllipticF, SymJ.PI / 2, 2) ≈ 1.8540746773013719 * (1 - im) / sqrt(2)
    # the values' slopes are the derivatives
    h = 1e-5
    for m in (0.5, 1.4, 2.0), p in (0.6, 0.985, 1.8, 2.8, 5.6, -0.985)
        w = sqrt(complex(1 - m * sin(p)^2))
        slope(f) = (f(p + h) - f(p - h)) / 2h
        @test isapprox(slope(q -> A(:EllipticE, q, m)), w; rtol = 1e-6)
        @test isapprox(slope(q -> A(:EllipticF, q, m)), 1 / w; rtol = 1e-6)
        @test isapprox(slope(q -> A(:EllipticPi, 0.3, q, m)), 1 / ((1 - 0.3sin(p)^2) * w); rtol = 1e-6)
    end
    # so are those of answers that use them
    for f in ((2 + 3csc(S.X)^2) / sqrt(csc(S.X)), sqrt(sec(S.X)))
        r = S.integrate(f, S.X; timeout = 60)
        at(e, z) = num(subs(e, S.X => Sym(z)))
        @test all(z -> isapprox((at(r, z + h) - at(r, z - h)) / 2h, at(f, z); rtol = 1e-5), (0.4, 1.1, 2.0, 5.6))
    end
end

@testset "verify" begin
    X = S.X
    # singular at x = 1, which the points avoid
    f = 1 / ((1 - X)^(3 // 2) * sqrt(1 + X))
    @test S._verify(sqrt(X + 1) / sqrt(1 - X), f)
    @test !S._verify(sqrt(X + 1) / sqrt(1 - X) + X, f)
    # a ₂F₁ whose argument, b x/a + 1, is on the branch cut for positive values (1.1.1.2 #294)
    F = SymJ.apply_function(:_₂F₁, Sym[Sym(1), Sym(3 // 2), Sym(5 // 2), b * X / a + 1])
    r = -2 * F * (a + b * X)^(3 // 2) / (3a)
    f = sqrt(a + b * X) / X
    @test S._verify(r, f)
    @test all(_ -> S._verify(r, f), 1:3) && !S._verify(2r, f)
    # on the cut, z > 1, at every real point: 4.1.0 #343's answer, and one as 4.1.2.1 #634's
    H(p...) = SymJ.apply_function(:_₂F₁, Sym[Sym.(p[1:3])..., p[4]])
    m, c = SymJ.Sym(:m), csc(X)
    r1 = H((1 - m) / 2, 1, (3 - m) / 2, c^2) * sin(X)^m * c / (1 - m)
    z = (3 + 2sin(X)) * 2 / (1 - sin(X))
    r2 = H(-m, 1 // 2 - m, 1 - m, z) * ((-5 - 5sin(X)) / (1 - sin(X)))^(1 // 2 - m) * cos(X) *
         (1 + sin(X))^(m - 1) * (3 + 2sin(X))^(-m) / (-5m)
    f2 = (1 + sin(X))^m * (3 + 2sin(X))^(-m - 1)
    for (r, f) in ((r1, sin(X)^m * sec(X)), (r2, f2))
        @test S._verify(r, f)
        @test !S._verify(-r, f) && !S._verify(2r, f) && !S._verify(r + X, f)
    end
end

@testset "formal derivatives" begin
    R = S.load_rules()
    X = S.X
    f, g = SymJ.SymFunction(:f), SymJ.SymFunction(:g)
    fp, gp = diff(f(X), X), diff(g(X), X)
    # reading 8.10's Derivative[n][f][x]
    D(n, h) = Any["Apply", Any["Apply", Any["Derivative", n], Any["List", h]], Any["List", "x"]]
    @test isequal(S.read_osr(D(2, "f")), diff(f(X), X, 2))
    @test isequal(S.read_osr(Any["Multiply", D(1, "f"), Any["g", "x"]]), fp * g(X))
    @test isequal(S.read_osr(D("n", "f")), S._fderiv(f, SymJ.Sym(:n), X))   # a symbolic order: ∂f(n, x)
    # 9.1's rules: the product and quotient rules, read backwards
    # (a sum is integrated term by term first, by 1.4.1, as in RUBI: f'g - fg' stays)
    @test S.integrate(fp * g(X) - f(X) * gp, X; rules = R) === nothing
    @test isequal(S.integrate((fp * g(X) - f(X) * gp) / g(X)^2, X; rules = R), f(X) / g(X))
    @test isequal(S.integrate((fp * g(X) - f(X) * gp) / (f(X) * g(X)), X; rules = R), log(f(X) / g(X)))
    # f'(x) f(x)^n and f'/f through the other rules; checked with f concrete
    for u in (fp * f(X)^3, fp / f(X), fp / sqrt(1 + f(X)))
        r = S.integrate(u, X; rules = R)
        @test r !== nothing && S._verify(r, u)
    end
    # Derivative[n_][f_][x_]: n and f read off the match; f as bound elsewhere
    @test S._fderiv_parts(diff(f(X), X, 3)) == (3, f)
    @test S._fderiv_parts(f(X)) === nothing && S._fderiv_parts(diff(sin(X), X)) === nothing
    @test S._derived_bindings(Dict{Symbol,Any}(Symbol("∂n∂f") => diff(f(X), X, 2), :f => g)) === nothing
    # a ∂ slot in a pattern, found by a walk (not by printing the pattern)
    @test S._has_partial(Expr(:call, :+, :(~a), Expr(:call, Symbol("~"), Symbol("∂n∂f"))))
    @test !S._has_partial(:(~a + ~b * x^2))
    @test S._has_partial(QuoteNode(Symbol("∂f")))
    @test S._has_partial("∂f")
    @test !S._has_partial(Expr(:call, :+, 2, 3.5, sin))
    @test S._has_partial(SymJ.Sym(Symbol("∂f")))
    # the check: a wrong answer stays wrong with f concrete
    @test !S._verify(f(X)^2, fp * f(X))
    @test S._verify(f(X)^2 / 2, fp * f(X))
end

@testset "OSR errata" begin
    # Python's json.dumps(…, ensure_ascii=False, separators=(",", ":"), sort_keys=True)
    @test S._canonical(Dict("b" => Any[1, "x\"y\\\n", nothing, true], "a" => "π")) ==
        "{\"a\":\"π\",\"b\":[1,\"x\\\"y\\\\\\n\",null,true]}"
    # every record's own digest, as OSR computes it
    recs = S.errata()
    @test !isempty(recs)
    @test all(e -> e["action"] == "replace" ? S._payload_sha(e["replacement"]) == e["replacement_sha256"] :
                   S._payload_sha(e["rule"]) == e["rule_sha256"], recs)
    # applying records: replace, enable before a rule, and a record that no longer matches
    r1 = Dict{String,Any}("id" => 1, "constraints" => Any[], "pattern" => "p", "result" => "wrong")
    r2 = Dict{String,Any}("id" => 2, "constraints" => Any[], "pattern" => "q", "result" => "s")
    new = Dict{String,Any}("constraints" => Any[], "pattern" => "p", "result" => "right")
    add = Dict{String,Any}("constraints" => Any["c"], "pattern" => "e", "result" => "t")
    rep = Dict{String,Any}("file_identity" => "F", "rule_id" => 1, "action" => "replace",
        "payload_sha256" => S._payload_sha(r1), "replacement" => new, "replacement_sha256" => S._payload_sha(new))
    en = Dict{String,Any}("file_identity" => "F", "rule_id" => 9, "action" => "enable", "insert_before" => 2,
        "rule" => add, "rule_sha256" => S._payload_sha(add))
    rs, applied = S._apply_errata(Any[r1, r2], "f.json", "F", Any[rep, en])
    @test [r["id"] for r in rs] == [1, 9, 2] && rs[1]["result"] == "right" && rs[2]["result"] == "t"
    @test [a.id for a in applied] == [1, 9] && r1["result"] == "wrong"     # the input is not changed
    @test S._apply_errata(Any[r1, r2], "f.json", "G", Any[rep, en])[1] == Any[r1, r2]   # another file
    stale = merge(rep, Dict{String,Any}("payload_sha256" => "0"^64))
    rs, applied = @test_logs (:warn, r"has changed since the record") S._apply_errata(Any[r1], "f.json", "F", Any[stale])
    @test rs[1]["result"] == "wrong" && isempty(applied)
    # the records for the rules we load all apply
    R = S.load_rules()
    mine = [e for e in recs if startswith(e["file_identity"], "rubi:")]
    @test length(R.errata) == length(mine)
    @test all(a -> any(r -> r.file == a.file && r.id == a.id, R.rules), R.errata)
    # 8.1 #52 (the residual Int, OSR #12) and 8.4 #27 (also its F guard)
    A(n, u) = SymJ.apply_function(n, Sym[u])
    for u in (A(:erf, a + b * log(x)) / x, A(:sinint, a + b * log(x)) / x)
        @test isantiderivative(S.integrate(u, x; rules = R), u)
    end
    # 9.1 cells 1 and 8 (OSR #13): f'(x) and f''/f'
    X = S.X
    f = SymJ.SymFunction(:f)
    @test isequal(S.integrate(diff(f(X), X, 2), X; rules = R), diff(f(X), X))
    @test isequal(S.integrate(diff(f(X), X, 2) / diff(f(X), X), X; rules = R), log(diff(f(X), X)))
end

@testset "fractional powers of linears" begin
    R = S.load_rules()
    X = S.X
    F = S.FUNCS
    # SubstForFractionalPowerOfLinear: {v, n, a + b x, c}, Int[u] = n c Subst[Int[v], x, (a + b x)^(1/n)]
    l = F["SubstForFractionalPowerOfLinear"](1 / (4 - X + sqrt(4 - X)), X)
    @test isequal(l[1], 1 / (X + 1)) && l[2] == 2 && isequal(l[3], 4 - X) && l[4] == -1
    @test F["SubstForFractionalPowerOfLinear"](sqrt(1 + X^2), X) === false
    @test S._qol_parts((1 + X) / (1 - X), X) == (1, 1, 1, -1)
    @test S._qol_parts(2 + 1 / (X + 3), X) == (7, 2, 3, 1)
    @test S._qol_parts(sqrt(X), X) === nothing
    @test !F["TryPureTanSubst"](atan(2 * tan(3 * X)), X) && F["TryPureTanSubst"](atan(X), X)
    # Apostol #19 and #114 (u = x^2, then a root of a linear function), and others
    for u in (X / sqrt((X^2 + 1)^(3 // 2) + X^2 + 1), X / (4 - X^2 + sqrt(4 - X^2)),
              1 / (sqrt(X) + X^(1 // 3)), 1 / (X * sqrt((1 + X) / (1 - X))))
        r = S.integrate(u, X; rules = R)
        @test r !== nothing && S._verify(r, u)
    end
end

@testset "trig substitutions" begin
    R = S.load_rules()
    X = S.X
    F = S.FUNCS
    # FunctionOfTrig[u, x], as 4.7.5's general substitutions call it
    @test isequal(F["FunctionOfTrig"](sin(2X) * cos(X), X), X) && F["FunctionOfTrig"](X^2, X) === false
    # FunctionOfQ[trig v, u, x]: RUBI's FunctionOfSinQ, FunctionOfCosQ, FunctionOfTanQ
    @test F["FunctionOfQ"](tan(X), 1 / (a^2 * sin(X)^2 + b^2 * cos(X)^2), X)
    @test F["FunctionOfQ"](sin(X), sin(X)^3 + cos(2X), X) && !F["FunctionOfQ"](sin(X), cos(X) * sin(X)^2, X)
    @test F["FunctionOfQ"](cos(X), sin(X)^2 * cos(X), X) && !F["FunctionOfQ"](cos(X), sin(X), X)
    @test F["FunctionOfQ"](tan(X), tan(X)^2, X, true) && !F["FunctionOfQ"](tan(X), sin(X)^2, X, true)
    # SubstFor[trig v, u, x]: SubstForTrig, with multiple angles
    @test isequal(F["SubstFor"](1 / (1 + X^2), tan(X), 1 / (a^2 * sin(X)^2 + b^2 * cos(X)^2), X), 1 / (a^2 * X^2 + b^2))
    @test isequal(F["SubstFor"](sin(X), sin(X)^3, X), X^3)
    s, c = S._multiple_angle(3, a, b)
    @test iszero(expand(s - (3 * b^2 * a - a^3))) && iszero(expand(c - (b^3 - 3 * a^2 * b)))
    # Apostol #145, by 4.7.5's t = tan x; 4.3.4.2 #28, whose substituted integrand has to
    # stay factored (it did not finish multiplied out)
    @test isequal(F["SubstFor"](1 / (1 + X^2), tan(X), (b * tan(X) + c * tan(X)^2) * cot(X) / (a + b * tan(X)), X),
                  factor((c * X + b) / ((b * X + a) * (X^2 + 1))))
    for u in (1 / (a^2 * sin(X)^2 + b^2 * cos(X)^2), 1 / (1 + cos(X)^2), sin(2X) / (1 + sin(X)^2))
        r = S.integrate(u, X; rules = R)
        @test r !== nothing && S._verify(r, u)
    end
end

@testset "hyperbolic substitutions" begin
    X = S.X
    F = S.FUNCS
    # FunctionOfQ[hyperbolic v, u, x]: RUBI's FunctionOfSinhQ, FunctionOfCoshQ, FunctionOfTanhQ
    @test F["FunctionOfQ"](tanh(X), 1 / (a^2 * sinh(X)^2 + b^2 * cosh(X)^2), X)
    @test F["FunctionOfQ"](sinh(X), sinh(X)^3 + cosh(2X), X) && !F["FunctionOfQ"](sinh(X), cosh(X) * sinh(X)^2, X)
    @test F["FunctionOfQ"](cosh(X), sinh(X)^2 * cosh(X), X) && !F["FunctionOfQ"](cosh(X), sinh(X), X)
    @test F["FunctionOfQ"](tanh(X), tanh(X)^2, X, true) && !F["FunctionOfQ"](tanh(X), sinh(X)^2, X, true)
    # SubstFor[hyperbolic v, u, x]: SubstForHyperbolic, with multiple angles
    @test isequal(F["SubstFor"](1 / (1 - X^2), tanh(X), 1 / (a^2 * sinh(X)^2 + b^2 * cosh(X)^2), X), 1 / (a^2 * X^2 + b^2))
    @test isequal(F["SubstFor"](sinh(X), sinh(X)^3, X), X^3)
    s, c = S._multiple_angle(3, a, b, true)
    @test iszero(expand(s - (3 * b^2 * a + a^3))) && iszero(expand(c - (b^3 + 3 * a^2 * b)))
end

@testset "time limit" begin
    R = S.load_rules()
    X = S.X
    # 1.3.1 #157: one _int on a large integrand tries the rules for minutes without entering
    # another _int; the limit is also checked before each rule and for each candidate match
    # (it is unevaluated after about 5 s now that ExpandIntegrand keeps factored forms: 1 s)
    u = X^2 / (X^6 + 18 * X^4 + 324 * X^3 + 108 * X^2 + 216)^2
    t = @elapsed st = S._check(u, R, 1.0)[1]
    @test st === :timeout && t < 30
end

@testset "PiecewiseLinearQ and FunctionOfLinear" begin
    R = S.load_rules()
    X = S.X
    F = S.FUNCS
    @test F["PiecewiseLinearQ"](log(c * exp(a + b * X)), X) && F["PiecewiseLinearQ"](atan(tan(2X)), X)
    @test !F["PiecewiseLinearQ"](log(X), X) && F["PiecewiseLinearQ"](a + b * X, atanh(coth(X)), X)
    # {f(x), a, b} for u = f(a + b x)
    l = F["FunctionOfLinear"](sqrt(2X + 1) + (4X + 2)^2, X)
    @test isequal(l[1], 4X^2 + sqrt(X)) && l[2] == 1 && l[3] == 2
    @test F["FunctionOfLinear"](X * sin(X), X) === false && F["FunctionOfLinear"](sin(X), X) === false
    for u in (X * atan(tan(a + b * X)), atanh(tanh(X))^2, 1 / (sqrt(2X + 1) + (2X + 1)), exp(2X + 1) / (1 + exp(2X + 1))^2)
        r = S.integrate(u, X; rules = R)
        @test r !== nothing && S._verify(r, u)
    end
end

@testset "NormalizeIntegrand" begin
    R = S.load_rules()
    X = S.X
    NI = S.FUNCS["NormalizeIntegrand"]
    @test any(r -> endswith(r.file, "9.3-Miscellaneous-integration-rules.json") && r.id == 67, R.rules)
    # like powers of x collected; the least power of x taken out of a sum of monomials
    @test isequal(NI(1 / (a * X^m + b * X^m)^3, X), 1 / ((a + b)^3 * X^(3m)))
    @test isequal(NI((a * X^2 + b * X^3)^2, X), X^4 * (a + b * X)^2)
    # powers of proportional linear factors merged; a sum that is not a polynomial factored
    v = NI((2X + 2)^2 * (X + 1)^3, X)          # one power of a linear factor
    @test v.kind == SymJ.MUL && length(v.args) == 1 && iszero(expand(v - 4 * (X + 1)^5))
    @test isequal(NI(sin(X)^2 / (sin(X) + sin(X)^2), X), sin(X) / (1 + sin(X)))
    # unchanged: u itself
    @test isequal(NI((X - 1)^2 / X, X), (X - 1)^2 / X)
    for u in (1 / (a * X^m + b * X^m)^3, sin(X)^2 / (sin(X) + sin(X)^2))
        r = S.integrate(u, X; rules = R)
        @test r !== nothing && S._verify(r, u)
    end
end

@testset "TrigReduce and ExpandTrigReduce" begin
    R = S.load_rules()
    X = S.X
    T = S.FUNCS["TrigReduce"]
    same(u, v) = abs(ComplexF64(N(subs(u - v, X => 0.37, a => 0.6, b => 1.3)))) < 1e-12
    @test isequal(T(sin(X)^3), 3 * sin(X) / 4 - sin(3X) / 4)
    @test isequal(T(sin(X)^2 * cos(X)^2), 1 // 8 - cos(4X) / 8)
    for u in (cos(a + b * X)^3, sin(X) * cos(2X), sinh(X)^3, cosh(a + b * X)^2 * sinh(a + b * X))
        @test same(T(u), u)
    end
    @test isequal(T(X * sin(X)), X * sin(X))                 # one factor to the first power: unchanged
    # x^m sin(a + b x)^n by 4.1.10 and 6.1.3, term by term to Si and Ci
    for u in (cos(X)^3 / X, sin(a + b * X)^2 / X, cos(X)^3 * sin(X)^2 / X, sinh(X)^3 / X)
        r = S.integrate(u, X; rules = R)
        @test r !== nothing && S._verify(r, u)
    end
end

@testset "Complex in patterns, ComplexFreeQ" begin
    R = S.load_rules()
    X = S.X
    C = S.FUNCS["ComplexFreeQ"]
    @test C(a * X + 2) && C(sqrt(Sym(2))) && !C(im * b) && !C(sin(2im * X)) && !C(sqrt(Sym(-3)))
    # the 4.1.10 rules with Complex[0, fz_] in their patterns load
    @test !any(s -> occursin("Complex", s.reason), R.skipped)
    # and give RUBI's forms: ∫ sin(i b x)/x = i Shi(b x), not Si(i b x)
    for (u, h) in ((sin(im * b * X) / X, :sinhint), (sin(im * b * X + im * a) / (b * X + a), :sinhint))
        r = S.integrate(u, X; rules = R)
        @test r !== nothing && S._verify(r, u) && occursin(string(h), string(r))
    end
end

@testset "the answer checked is the one integrate gives" begin
    # raw, it has csc(i(c + d x) + π/2) for sech(c + d x), and floats put a sqrt's base below
    # its cut (6.5.3 #131): integrate's form, as RUBI's, is checked
    u = sqrt(a + b * sech(c + d * S.X))
    st, _, r = S._check(u, S.load_rules(), 30.0)
    @test st === :verified
    @test !has(r, Sym(im)) && !occursin("csc", string(r))
    # log(e^x) as x would divide by x - log(e^x) = 0 (3.5 #153): the answer keeps log(e^x),
    # and matches RUBI's (numerically it is 0/0)
    L = log(exp(S.X))
    u = 1 / (S.X * L)
    r = S.integrate(u, S.X; rules = S.load_rules())
    @test r isa Sym && has(r, L)
    e = log(L) / (S.X - L) - log(S.X) / (S.X - L)
    @test S._check(u, S.load_rules(), 30.0; expected = e)[1] === :verified
end

@testset "formal check against the expected answer" begin
    X = S.X
    # RUBI's ∫ (c + d x) csch(a + b x): its form fails the numeric check (atanh(exp(a + b x))
    # and polylogs of exp(a + b x) on their branch cuts), and matches the expected answer
    e = (-2d * X - 2c) * atanh(exp(b * X + a)) / b - d * S.FUNCS["PolyLog"](2, -exp(b * X + a)) / b^2 +
        d * S.FUNCS["PolyLog"](2, exp(b * X + a)) / b^2
    r = -2 * atanh(exp(b * X + a)) * d * X / b - 2 * atanh(exp(b * X + a)) * c / b -
        d * S.FUNCS["PolyLog"](2, -exp(b * X + a)) / b^2 + d * S.FUNCS["PolyLog"](2, exp(b * X + a)) / b^2
    @test S._formal_match(r, e) && S._formal_match(r + 3, e)      # up to a constant
    @test !S._formal_match(r + X, e)
    @test S._formal_match(im * cot(im * a * X), coth(a * X))          # Mathematica's Cot[I u] = -I Coth[u]
    @test S._formal_match((X + 1) * (X - 1) / (X^2 - 1) + log(X), log(X))
    u = (c + d * X) * csch(a + b * X)
    @test first(S._check(u, S.load_rules(), 30.0; expected = e)) === :verified
    # Ci(i w) = Chi(w) + iπ/2, Si(i w) = i Shi(w), and π/2 shifts (7.3.4 #483's answer)
    ci(z) = SymJ.apply_function(:cosint, Sym[z]); chi(z) = SymJ.apply_function(:coshint, Sym[z])
    si(z) = SymJ.apply_function(:sinint, Sym[z]); shi(z) = SymJ.apply_function(:sinhint, Sym[z])
    @test S._formal_match(5 * ci(3im * atanh(a * X)) / 16 + ci(im * atanh(a * X)) / 8, 5 * chi(3atanh(a * X)) / 16 + chi(atanh(a * X)) / 8)
    @test S._formal_match(im * si(im * b * X) + sin(a * X + SymJ.PI / 2), -shi(b * X) + cos(a * X))
    @test !S._formal_match(ci(im * b * X), shi(b * X))
    # r - e the same at several x, numerically: erf of (-1)^(1/4) z for Fresnel (5.2.2 #82's kind)
    w = sqrt(asin(a * X)); ω = Sym(-1)^(1 // 4)
    fs(z) = SymJ.apply_function(:fresnels, Sym[z]); erfi(z) = SymJ.apply_function(:erfi, Sym[z])
    r = ω * sqrt(Sym(π)) * (SymJ.apply_function(:erf, Sym[ω * w]) - erfi(ω * w)) / 2
    @test S._const_diff(r, sqrt(2Sym(π)) * fs(sqrt(2 / Sym(π)) * w) + 3, w)
    @test !S._const_diff(r + X, sqrt(2Sym(π)) * fs(sqrt(2 / Sym(π)) * w), w)
    # answers equal up to a constant that changes where u leaves the real domain: x atanh(x) +
    # log(1 - x^2)/2 and x atanh(x) + log(x^2 - 1)/2 differ by -iπ/2 for x < 1, by +iπ/2 past
    # it, where atanh(x) is not real; compared only where u is real (7.3.2 #95, 7.2.4b #26)
    let u = atanh(X), r = X * atanh(X) + log(1 - X^2) / 2, e = X * atanh(X) + log(X^2 - 1) / 2
        @test !S._const_diff(r, e, u)
        @test S._const_diff(r, e, u; real_u = true)
        @test !S._const_diff(r + X, e, u; real_u = true)
    end
end

@testset "trig products in Mathematica's form" begin
    R = S.load_rules()
    X = S.X
    T = S._trig_canonical
    # a function with its reciprocal, and sin/cos ratios, as Mathematica evaluates them
    @test isequal(T(1 / csc(X)), sin(X)) && isequal(T(csc(X) * sin(X)^2), sin(X))
    @test isequal(T(cos(X) * tan(X)), sin(X)) && isequal(T(sin(X) / cos(X)), tan(X))
    @test isequal(T(sin(X)^2 / cos(X)^3), sec(X) * tan(X)^2) && isequal(T(1 / sin(X)^2), csc(X)^2)
    @test isequal(T(cosh(X) * tanh(X)), sinh(X)) && isequal(T(sinh(X) * csch(X)^3), csch(X)^2)
    # left alone: one function to a positive power, a non-integer power, different arguments
    @test isequal(T(tan(X)^2), tan(X)^2) && isequal(T(sqrt(sin(X)) / cos(X)), sec(X) * sqrt(sin(X)))
    @test isequal(T(sin(X) * csc(2X)), sin(X) * csc(2X))
    for u in (1 / csc(X), csc(X) * sin(X)^2, cot(X)^2 / csc(X), cos(X)^2 * tan(X), csch(X)^3 * sinh(X))
        r = S.integrate(u, X; rules = R)
        @test r !== nothing && S._verify(r, u)
    end
end

@testset "Euler substitutions" begin
    R = S.load_rules()
    X = S.X
    E = S.FUNCS["EulerIntegrandQ"]
    @test E(1 / (X + sqrt(X^2 + X + 1)), X) && E(sqrt(X^2 + 2X + 3) / (X + sqrt(X^2 + 2X + 3)), X)
    @test !E(1 / ((X^2 + 1) * sqrt(X^2 + X + 1)), X) && !E(X / (X + sqrt(X^2 - 1))^3, X)
    # the three substitutions: c > 0, a > 0, and neither (a < 0, c < 0)
    for u in (1 / (X + sqrt(X^2 + X + 1)), 1 / (X - sqrt(1 + X - X^2))^2, 1 / (2X + sqrt(-X^2 + 3X - 2)))
        @test S.FUNCS["FunctionOfSquareRootOfQuadratic"](u, X) !== false
        r = S.integrate(u, X; rules = R)
        @test r !== nothing && S._verify(r, u)
    end
end

@testset "integrate: timeout, and per-call state" begin
    R = S.load_rules()
    # a time limit: nothing (status :timeout), at the first check
    t = @elapsed r = S.integrate(sqrt(tan(x)), x; rules = R, timeout = 1e-3)
    @test r === nothing && t < 1.0
    tr = S.integrate(sqrt(tan(x)), x; rules = R, timeout = 1e-3, trace = true)
    @test tr.result === nothing && tr.status === :timeout
    tr = S.integrate(x^2, x; rules = R, trace = true)
    @test isequal(tr.result, x^3 / 3) && tr.status === :integrated && !isempty(tr.steps)
    @test S.integrate(exp(x^2) * x^2 / log(x), x; rules = R, trace = true).status === :unevaluated
    # the deprecated session-wide deadline is still honored
    old = S._DEADLINE[]
    S._DEADLINE[] = time() - 1
    try
        @test S.integrate(x^2, x; rules = R) === nothing
    finally
        S._DEADLINE[] = old
    end
    # a nested call keeps the outer deadline; the state is restored after a call
    Base.ScopedValues.with(S._CALL => S._new_call(R, nothing, -1)) do
        @test S.integrate(x^2, x; rules = R) === nothing
    end
    @test S._state() === S._NO_CALL && S._state().deadline == Inf && isempty(S._NO_CALL.stack)
    # calls on other tasks are independent: one timing out does not stop the other
    t1 = Threads.@spawn S.integrate(sqrt(tan(x)), x; rules = R, timeout = 1e-3)
    t2 = Threads.@spawn S.integrate(x * cos(x), x; rules = R)
    @test fetch(t1) === nothing && isequal(fetch(t2), x * sin(x) + cos(x))
end

@testset "SimplerIntegrandQ" begin
    X = S.X
    Q = S.FUNCS["SimplerIntegrandQ"]
    # common factors cancelled first; then fewer leaves, or lower degrees
    @test Q(1 / (X + 1), (X - 1) / ((X + 1) * (X^2 - 1) / (X + 1)), X)
    @test !Q(X^2 + 2X + 1, (X + 1)^2, X)
    @test Q(log(X), (X^2 - 1) * log(X) / ((X - 1) * (X + 1)), X)
    @test S._rational_function_exponents((X^2 + 1) / (X^3 - X), X) == (2, 3)
    @test S._rational_function_exponents(X + 1 / X, X) == (2, 1)
    @test S._cancel_common_factors(sin(X) * (X + 1), sin(X) * X^2) == (X + 1, X^2)
end

@testset "rule index" begin
    R = S.load_rules()
    X = S.X
    ix = R.index
    @test length(ix.masks) == length(R.rules) && haskey(ix.bits, :sin) && haskey(ix.bits, :asech)
    # the index never skips a rule whose pattern matches
    for u in (sin(X)^3, X^2 * exp(X), asech(a * X) / X, sqrt(1 + X^2), (a + b * X)^m * (c + d * X)^m,
              log(X) * sin(X) / (1 + tan(X)), atan(X) / (1 + X^2), cosh(X)^2 * sinh(X))
        hm = S._head_mask(u, ix.bits)
        @test !any(i -> !S._may_match(ix, i, hm) && S._pattern_matches(R.rules[i], u), eachindex(R.rules))
    end
    # and skips most rules for an algebraic integrand (none of the trig, log, inverse … rules)
    @test count(i -> S._may_match(ix, i, S._head_mask(X^2 + 1, ix.bits)), eachindex(R.rules)) < length(R.rules) / 2
    # a check mode that tries the skipped rules too (finds none that match)
    S.INDEX_CHECK[] = true
    try
        @test S.integrate(x * sin(x)^2, x; rules = R) !== nothing && S.INDEX_MISSES[] == 0
    finally
        S.INDEX_CHECK[] = false
    end
end

@testset "LinearQ, QuadraticQ of a list" begin
    X = S.X
    lq, qq = S.FUNCS["LinearQ"], S.FUNCS["QuadraticQ"]
    @test lq(Any[a + b * X, c + d * X], X) && !lq(Any[a + b * X, c + d * X^2], X) && lq(Any[], X)
    @test qq(Any[a + b * X^2, c + d * X + X^2], X) && !qq(Any[a + b * X^2, c + d * X], X)
    @test lq(a + b * X, X) && !lq(a, X) && qq(X^2, X) && !qq(X, X)
    # as a rule's constraint, with the list built by OSR's List
    c1 = S.Ctx(Dict{Symbol,Any}(:u => a + b * X, :v => c + d * X), 0)
    @test S.ev(Any["LinearQ", Any["List", "u", "v"], "x"], c1) === true
end

@testset "SymJ's time limit" begin
    X = S.X
    @test S._timedout(S.TimedOut()) && S._timedout(SymJ.TimeLimitExceeded(1.0)) && !S._timedout(ErrorException("x"))
    # the checker's formal comparison: cancel needed, and stopped by a limit (then false,
    # and the numeric check decides)
    q = X + a + b + c + 1
    r = expand(q^6 * (X - a)) / expand(q^5)
    e = expand(q * (X - a)) + 7
    @test S._formal_match(r, e)
    @test !SymJ.with_time_limit(() -> S._formal_match(r, e), 0.0)
    # integrate's timeout also stops SymJ's computations inside the rules
    t0 = time()
    v = S.integrate(subs(r, X => x), x; trace = true, timeout = 0.5)
    @test v.status === :timeout && time() - t0 < 5
    # and so does a SymJ time limit around the call, without a timeout
    t0 = time()
    v = SymJ.with_time_limit(() -> S.integrate(subs(r, X => x), x; trace = true), 0.5)
    @test v.status === :timeout && time() - t0 < 5
end

@testset "EqQ, SameQ of functions" begin
    for (F, yes, no) in ((sin, "Sin", "Cos"), (cot, "cot", "Tan"), (asinh, "Asinh", "Asin"))
        c1 = S.Ctx(Dict{Symbol,Any}(:F => F), 0)
        @test S.ev(Any["EqQ", "F", yes], c1) === true && S.ev(Any["EqQ", "F", no], c1) === false
        @test S.ev(Any["SameQ", "F", yes], c1) === true && S.ev(Any["UnsameQ", "F", no], c1) === true
        @test S.ev(Any["NeQ", "F", no], c1) === true
        @test S.ev(Any["Or", Any["EqQ", "F", no], Any["EqQ", "F", yes]], c1) === true
    end
    c1 = S.Ctx(Dict{Symbol,Any}(:F => sin, :u => sin(x)), 0)
    @test S.ev(Any["EqQ", "F", "u"], c1) === false       # a function is not an expression
    @test S.FUNCS["EqQ"](sin(x), sin(x)) && !S.FUNCS["EqQ"](sin(x), cos(x))
end

@testset "MonomialQ, PowerVariableExpn, PolynomialInQ" begin
    X = S.X
    F = S.FUNCS
    @test F["MonomialQ"](X, X) && F["MonomialQ"](3X^2, X) && F["MonomialQ"](a * X^m, X) && F["MonomialQ"](Any[X, 2X^3], X)
    @test !F["MonomialQ"](X^2 + 1, X) && !F["MonomialQ"](a, X) && !F["MonomialQ"](sin(X), X)
    # u = f[(c x)^n] with GCD[m, n] > 1: {x^(m/g) f[(c x)^(n/g)], g, c}
    v = F["PowerVariableExpn"](sin(X^2) / (1 + X^4), Sym(2), X)
    @test v isa AbstractVector && isequal(v[2], Sym(2)) && isequal(v[3], Sym(1)) && iszero(simplify(v[1] - X * sin(X) / (1 + X^2)))
    @test F["PowerVariableExpn"](sin(X), Sym(2), X) === false && F["PowerVariableExpn"](sin(X^2), Sym(1) // 2, X) === false
    @test F["PolynomialInQ"](sin(X)^2 + 3sin(X), sin(X), X) && !F["PolynomialInQ"](sin(X)^2 + X, sin(X), X)
    @test isequal(F["PolynomialInSubst"](sin(X)^2 + 3sin(X), sin(X), X), X^2 + 3X)
    @test iszero(expand(F["PolynomialInSubst"]((2X + 1)^2 + 3, 2X + 1, X) - (X^2 + 3)))
    # a rule they let load: the substitution t = x^2 (9.3 #49)
    @test S.integrate(asec(a * x^2) / x, x) !== nothing
end

@testset "PolyGCD" begin
    X = S.X
    G = S.FUNCS["PolyGCD"]
    # the factors free of x go: 3a (x + 1), not 3a x + 3a
    @test isequal(G(expand(3a * (X + 1) * X), expand(6a * b * (X + 1)^2), X), X + 1)
    @test isequal(G(expand((a * X + b)^2 * (X + 1)), expand(2a * (a * X + b) * (X^2 + 1)), X), a * X + b)
    @test isequal(G(expand(a * (X^2 + 1)), Sym(3), X), Sym(1)) && isequal(G(X^2 + 1, X + 3, X), Sym(1))
end

@testset "a float disagreement is confirmed exactly" begin
    X = S.X
    @test S._exact_zero(sin(X)^2 + cos(X)^2 - 1, [X => Sym(1 // 3)])
    @test !S._exact_zero(sin(X), [X => Sym(1 // 3)])
end

@testset "Expon, with Min" begin
    X = S.X
    c(u) = S.Ctx(Dict{Symbol,Any}(:u => u), 0)
    @test isequal(S.ev(Any["Expon", "u", "x"], c(X^3 + X^2)), Sym(3))
    @test isequal(S.ev(Any["Expon", "u", "x", "Min"], c(X^3 + X^2)), Sym(2))
    @test isequal(S.ev(Any["Expon", "u", "x", "Min"], c(a * X^4 + X + 1)), Sym(0))
    @test isequal(S.ev(Any["Expon", "u", "x", "Max"], c(a * X^4 + X)), Sym(4))
end

@testset "ExpandIntegrand: rational factors in partial fractions" begin
    X = S.X
    E = S.FUNCS["ExpandIntegrand"]
    v = E(sin(X) / (X^3 + X^2), X)
    @test v.kind == SymJ.ADD && length(S._terms(v)) == 3 && iszero(simplify(v - sin(X) / (X^3 + X^2)))
    @test isequal(E(sin(X) * (X^3 - X) / (X^2 + X)^2, X), 2sin(X) / (X + 1) - sin(X) / X)
    @test S.integrate(sin(x) / (x^3 + x^2), x) !== nothing
end

@testset "ExpandIntegrand: a quadratic denominator over its roots" begin
    X = S.X
    E = S.FUNCS["ExpandIntegrand"]
    for u in (1 / (X^2 + 1), (X + 1) / (X^2 + X + 1), 3 / (X^2 - 2))
        v = E(u, X)
        @test v.kind == SymJ.ADD && length(S._terms(v)) == 2 && iszero(simplify(v - u))
    end
    @test E(1 / (X^3 + 1), X).kind == SymJ.ADD            # not quadratic: partial fractions
    # a quadratic that factors over the rationals: partial fractions, no sqrt(b^2)
    @test !occursin("sqrt", string(E(1 / (c * X^2 + b * X), X)))
    # ExpandIntegrand[u, v, x]: v expanded on its own, each term times u
    @test length(S._terms(E(exp(X), 1 / (X^2 + 1), X))) == 2
    @test S.integrate(exp(x) / (x^2 + 1), x) !== nothing && isequal(S.integrate(1 / (x^2 + 1), x), atan(x))
end

@testset "ExpandIntegrand, ExpandTrig: over the roots of a binomial or quadratic" begin
    X = S.X
    @syms a b c d
    E = S.FUNCS["ExpandIntegrand"]
    # a term for each root (and power); equal to the original numerically
    for (v, k) in (((a + b * X^2)^-2, 2), (X / (a + b * X^3), 3), (X^2 / (a + b * X^3)^2, 3))
        w = E(sin(X), v, X)
        @test length(S._terms(w)) >= k
        @test abs(S._value_at(w - sin(X) * v, X)) < 1e-10
    end
    # a rational function alone keeps its real partial fractions
    @test !occursin("ρ", string(E((a + b * X^2)^-2, X))) && S._split_roots(1 / (a + b * X)) === nothing
    # ExpandTrig: in the trig function, over the roots of the quadratic
    v = sin(X)^2 / (a + b * sin(X) + c * sin(X)^2)
    w = S.FUNCS["ExpandTrig"](v, X)
    @test length(S._terms(w)) == 3 && abs(S._value_at(w - v, X)) < 1e-10
    @test isequal(S.FUNCS["ExpandTrig"](sin(X) * (a + b * sin(X)), X), expand(sin(X) * (a + b * sin(X))))
    # 4.1.11 #74, 4.1.11 #105, 6.2.2 #74, 4.1.9 #4, 4.1.9 #7: unevaluated before
    for u in (sin(d * X + c) * X / (a + b * X^2)^3, sin(d * X + c) / (a + b * X^3)^2, cosh(d * X + c) * X / (a + b * X^2)^3,
              sin(X) / (a + b * sin(X) + c * sin(X)^2), csc(X)^2 / (a + b * sin(X) + c * sin(X)^2))
        r = S.integrate(u, X; timeout = 60)
        @test r !== nothing && S._verify(r, u)
    end
end

@testset "cycles up to constant factors" begin
    X = S.X
    @syms e n
    D = c * X^(2n) + a
    # the same integrand times a constant (inside a power too) has the same key
    @test isequal(S._cycle_key((2e^2 * X^n + 2d * e)^2 / D), S._cycle_key((e * X^n + d)^2 / D))
    @test isequal(S._cycle_key((8d * e^3 * X^n + 4e^4 * X^(2n) + 4d^2 * e^2) / D), S._cycle_key((2d * e * X^n + e^2 * X^(2n) + d^2) / D))
    @test !isequal(S._cycle_key((X + 1)^2), S._cycle_key((X + 2)^2))
    # taking a constant out of a sum is progress, not a cycle (4.2.2.3 #1)
    @syms y
    @test S.integrate(1 / (c * sin(y) - c), y) !== nothing
end

@testset "integrands remembered within an integration" begin
    X = S.X
    R = S.load_rules()
    st = S.CallState(R, nothing, Inf)
    Base.ScopedValues.with(S._CALL => st) do
        @test S._has_int(S._int(X^X, 0))              # no rule integrates it
        @test X^X in st.failed
        r = S._int(X * sin(X), 0)
        @test isequal(st.done[X * sin(X)], r)
        @test isequal(S._int(X * sin(X), 0), r)
        @test S._has_int(S._int(X^X, 0))
    end
    @test isempty(st.stack) && st.cycle_low == typemax(Int)
    # a failure cut by a cycle back to an integrand above it is not remembered
    st = S.CallState(R, nothing, Inf)
    Base.ScopedValues.with(S._CALL => st) do
        push!(st.stack, X^X); push!(st.keys, X^X)
        @test_throws S.Cycle S._int(X^X, 1)
        @test st.cycle_low == 1
    end
    # with a trace, answers are not reused (each step is recorded)
    st = S.CallState(R, S.OSRRule[], Inf)
    Base.ScopedValues.with(() -> S._int(X * sin(X), 0), S._CALL => st)
    @test isempty(st.done) && !isempty(st.trace)
end

@testset "EqQ between plain slots: one slot in the pattern" begin
    X = S.X
    R = S.load_rules()
    r16 = only(filter(r -> occursin("9.3-", r.file) && r.id == 16, R.rules))
    @test S._slot_aliases(r16.pattern[2], r16.constraints) == Dict("w" => "v", "y" => "v", "z" => "v")
    # optional or typed slots are left alone
    @test isempty(S._slot_aliases(Any["Multiply", "u_.", "v_"], Any[Any["EqQ", "u", "v"]]))
    @test isempty(S._slot_aliases(Any["Multiply", "m_integer", "n_"], Any[Any["EqQ", "m", "n"]]))
    # a rule with aliases still applies, with the renamed slot bound for its result
    u = (1 + 2sin(X))^2 * (3 - sin(X))^(1//2) * cos(X)
    r = S.integrate(u, X)
    @test r !== nothing && S._verify(r, u)
end

@testset "With: Simplify[e] tested numerically against FreeQ first" begin
    @test S._freeq_locals(Any["Condition", "v", Any["FreeQ", "c", "x"]]) == ["c"]
    @test S._freeq_locals(Any["Condition", "v", Any["And", Any["FreeQ", "c", "x"], Any["NeQ", "a", 0]]]) == ["c"]
    @test isempty(S._freeq_locals(Any["Int", "v", "x"]))
    X = S.X
    @syms a b
    R = S.load_rules()
    r26 = only(filter(r -> occursin("9.3-", r.file) && r.id == 26, R.rules))
    st = S._new_call(R, nothing, 60.0)
    # 9.3 #26 does not apply here; it fails on the numeric test, without Simplify
    Base.ScopedValues.with(S._CALL => st) do
        @test r26.rule((a*b + a*b*sin(X))/(sqrt(a + b*sin(X))*sin(X)^(3//2))) === nothing
    end
    # and still applies where c is free of x: Int[x (a + b x^2 x^2)^m] by v = w = x
    u = X^3 * (1 + X^4)^2
    r = S.integrate(u, X)
    @test r !== nothing && S._verify(r, u)
end

@testset "a failed Condition is a value, and the rule does not apply" begin
    X = S.X
    R = S.load_rules()
    r9 = only(filter(r -> occursin("9.3-", r.file) && r.id == 9, R.rules))
    @syms a b
    st = S._new_call(R, nothing, 60.0)
    Base.ScopedValues.with(S._CALL => st) do
        # 9.3 #9 (u y^m z^n with DerivativeDivides[y z, ...]) has no match here
        @test r9.rule(sqrt(a + b*sin(X))*(a - 2b*sin(X))/sqrt(sin(X))) === nothing
    end
    # a With rule whose condition holds still applies (9.3 #8, u y^m with u = y')
    u = cos(X) * sin(X)^(1//3)
    r = S.integrate(u, X)
    @test r !== nothing && S._verify(r, u)
end

@testset "polynomials in x^k; gcd only of polynomial coefficients" begin
    X = S.X
    @syms f g
    u = g^2 * X^4 + 2f * g * X^2 + f^2
    # SymJ's Poly(u, x^2) threw for this; the coefficients come from those in x
    @test isequal(S._coeffs(u, X^2), Sym[f^2, 2f * g, g^2])
    @test S.FUNCS["Expon"](u, X^2) == 2
    @test isequal(S.FUNCS["Coefficient"](u, X^2, Sym(1)), 2f * g)
    @test S.FUNCS["QuadraticQ"](u, X^2)
    # not polynomials in x^2: an odd power, or x in a function
    @test S._coeffs(X^3 + X^2, X^2) === nothing
    @test S._coeffs(sin(X) * X^2 + 1, X^2) === nothing
    # gcd is skipped for coefficients it can't take; the sum is kept
    @test S._gcd_ok(2a * b^2 + 3) && !S._gcd_ok(sqrt(a)) && !S._gcd_ok(sin(a)) && !S._gcd_ok(1 / a)
    @test isequal(S._primitive_sum(sqrt(a) * X + sqrt(a)), sqrt(a) * X + sqrt(a))
    @test isequal(S._primitive_sum(2a * X + 2a), X + 1)
end

@testset "guards: coefficients remembered; PseudoBinomialPairQ stops early" begin
    X = S.X
    R = S.load_rules()
    st = S.CallState(R, nothing, Inf)
    u = 3X^2 + 2X + 1
    Base.ScopedValues.with(S._CALL => st) do
        cs = S._coeffs(u, X)
        @test isequal(cs, Sym[1, 2, 3])
        @test haskey(st.coeffs, (u, X))
        @test S._coeffs(u, X) === cs                  # the same vector, not recomputed
        @test S._coeffs(sin(X), X) === nothing && haskey(st.coeffs, (sin(X), X))
    end
    @test isempty(S._NO_CALL.coeffs)                  # nothing kept outside an integration
    @test isequal(S._coeffs(u, X), Sym[1, 2, 3])
    pq = S.FUNCS["PseudoBinomialPairQ"]
    @test pq(expand((1 + 2X)^3 + 5), expand((1 + 2X)^3 + 7), X)
    @test !pq(expand((1 + 2X)^3 + 5), expand((1 + 3X)^3 + 7), X)
    @test !pq(expand((1 + 2X)^3 + 5), expand((1 + 2X)^4 + 7), X)
    @test !pq(sin(X), expand((1 + 2X)^3 + 7), X)
end

@testset "Subst of inverse functions by x -> b x^n, n < 0 (RUBI's SubstAux)" begin
    X = S.X
    @syms c
    Subst = S.FUNCS["Subst"]
    # SubstAux: ArcSin[a x] with x -> 1/x is ArcCsc[x/a], not ArcSin[a/x] (they differ on the cut)
    @test isequal(Subst(asin(X / c) / X, X, 1 / X), acsc(c * X) * X)
    @test isequal(Subst(acosh(c * X^2), X, 2 / X), asech(X^2 / (4c)))
    @test isequal(Subst(atan(X) + X, X, 1 / X), acot(X) + 1 / X)
    # other substitutions as before
    @test isequal(Subst(asin(X) + X, X, X + 1), asin(X + 1) + X + 1)
    @test isequal(Subst(asin(X), X, 1 / (X + 1)), asin(1 / (X + 1)))
    # 7.5.1 #99 (x -> 1/x into ArcCosh[x/c]) now verifies
    u = (Sym(:a) + asech(c * X) * Sym(:b)) * (Sym(:e) * X^2 + Sym(:d)) / X^3
    r = S.integrate(u, X; timeout = 60)
    @test r !== nothing && S._verify(r, u)
end

@testset "_coeffs: SymJ.ispolynomial before Poly" begin
    X = S.X
    @syms a
    @test isequal(S._coeffs_uncached(a * X^2 + sin(a), X), Sym[sin(a), 0, a])
    @test S._coeffs_uncached(X^2 + sin(X), X) === nothing
    @test S._coeffs_uncached(X^2 + 1 / (X + 1), X) === nothing
end

@testset "patterns: a non-integer power of a product with a slot stays a power (SymJ)" begin
    X = S.X
    @syms a b
    P(n) = SymJ.pattern(S.pat(n))
    bsin = Any["Multiply", "b.", Any["sin", "x_"]]
    # (~!b sin(x))^(3/2) stays a power, so it matches sin(x)^(3/2) with b = 1 (SymJ #301, #302;
    # before, SymJ multiplied it out to sin(x) sqrt(sin(x) ~!b) ~!b)
    @test occursin("*~!b)^(3/2)", string(P(Any["Power", bsin, Any["Multiply", 3, Any["Power", 2, -1]]])))
    R = S.load_rules()
    # 4.1.3.1 #29, (A + B sin)/((b sin)^(3/2) sqrt(c + d sin)), now matches (EllipticE)
    # (the first of two: the second is for sin(x) sqrt(b sin(x)), see _split_power_rule)
    r29 = first(filter(r -> occursin("4.1.3.1-", r.file) && r.id == 29, R.rules))
    st = S._new_call(R, nothing, 60.0)
    w = Base.ScopedValues.with(S._CALL => st) do
        r29.rule((sin(X) + 1) / (sqrt(a + b * sin(X)) * sin(X)^(3//2)))
    end
    @test w !== nothing && occursin("EllipticE", string(w))
    # 9.2 #4, 1/(u_ v_), still matches (7.4.1 #181)
    u = 1 / (acoth(tanh(b * X + a))^3 * X)
    r = S.integrate(u, X; timeout = 60)
    @test r !== nothing && S._verify(r, u)
    for u in (sqrt(a + b * sin(X)) / sin(X)^(3//2), sqrt(a + b * cos(X)) / cos(X)^(3//2))
        r = S.integrate(u, X; timeout = 60)
        @test r !== nothing && S._verify(r, u)
    end
end

@testset "DeactivateTrig: FixInertTrigFunction, in part" begin
    X = S.X
    @syms a b A B C
    D(u) = S.FUNCS["DeactivateTrig"](u, X)
    # an integer power of csc beside a power of a sum in sin is a power of sin
    @test isequal(D(sqrt(a + a * sin(X)) * csc(X)), sqrt(a + a * sin(X)) / sin(X))
    @test isequal(D((a + b * sin(X))^3 * csc(X)^2), (a + b * sin(X))^3 / sin(X)^2)
    # sec beside a sum in cos: 1/cos, then cos as sin(x + π/2)
    @test isequal(D(sqrt(a + a * cos(X)) * sec(X)), sqrt(a + a * sin(X + SymJ.PI / 2)) / sin(X + SymJ.PI / 2))
    # a power that is not an integer is left (RUBI's 4.7.1 does those)
    @test isequal(D(sqrt(a + b * sin(X)) * csc(X)^(1//2)), sqrt(a + b * sin(X)) * csc(X)^(1//2))
    @test S._power_of_trig_sum(sqrt(a + b * sin(X)), :sin, X)
    @test S._power_of_trig_sum(A + B * sin(X) + C * sin(X)^2, :sin, X)
    @test !S._power_of_trig_sum(sin(X), :sin, X)
    # cot^m beside a sum in sin alone is tan^-m, tan^m beside one in cos cot^-m
    # (4.1.1.3 #97: cot^2 (a + a sin)^(3/2) for 4.1.1.3 #11's (a + b sin)^m/tan^2)
    F(u) = S._fix_inert_trig(S._s(u), X)
    @test isequal(F(cot(X)^2 * (a + a * sin(X))^(3//2)), tan(X)^-2 * (a + a * sin(X))^(3//2))
    @test isequal(F(tan(X)^3 * (a + b * cos(X)^2)^(1//3)), cot(X)^-3 * (a + b * cos(X)^2)^(1//3))
    # with another factor: tan^m as sin^m/cos^m (a linear sum, a nonzero)
    @test isequal(F(X * tan(X)^2 * (a + b * sin(X))^3), sin(X)^2 / cos(X)^2 * X * (a + b * sin(X))^3)
    @test isequal(F(X * tan(X)^2 * (b * sin(X))^3), X * tan(X)^2 * (b * sin(X))^3)
    for u in (cot(X)^2 * (a + a * sin(X))^(3//2), cot(X)^2 * (a + a * sin(X))^(5//2))  # 4.1.1.3 #97, #101
        r = S.integrate(u, X; timeout = 60)
        @test r !== nothing && S._verify(r, u)
    end
    u = sqrt(a + a * cos(X)) * sec(X)
    r = S.integrate(u, X; timeout = 60)
    @test r !== nothing && S._verify(r, u)
end

@testset "UnifyInertTrigFunction: products, and powers in sums" begin
    X = S.X
    @syms a b
    U(u) = S._unify_inert_trig(u, X)
    P = SymJ.PI / 2
    # down by π/2 when a factor outside the sums is sin or csc, up otherwise
    @test isequal(U(csc(X)^2 / (a + b * sec(X))), sec(X - P)^2 / (a - b * csc(X - P)))
    @test isequal(U(sin(X)^2 / (a + b * cos(X))), cos(X - P)^2 / (a - b * sin(X - P)))
    @test isequal(U(tan(X)^3 / (a + b * sec(X))), -cot(X + P)^3 / (a + b * csc(X + P)))
    @test isequal(U(cos(X)^2 / (a + b * cot(X))), sin(X + P)^2 / (a - b * tan(X + P)))
    # sums in sin are left
    @test isequal(U(sec(X) / (a + b * sin(X))), sec(X) / (a + b * sin(X)))
    # a power of csc in a sum: up, to sec; a power of sec in a sum is left
    @test isequal(U(sqrt(a + b * csc(X)^2)), sqrt(a + b * sec(X + P)^2))
    @test isequal(U(cos(X) * sqrt(a + b * csc(X)^2)), sin(X + P) * sqrt(a + b * sec(X + P)^2))
    @test isequal(U(sqrt(a + b * sec(X)^2)), sqrt(a + b * sec(X)^2))
    # but (d csc)^m (a + b csc^2) is left and (d sec)^m (a + b sec^2) is in csc (4.5.4.1)
    @syms d
    for (c, m) in ((Sym(1), Sym(-1//2)), (d, Sym(3//2)), (Sym(1), Sym(2)))
        u = (c * csc(X))^m * (a + b * csc(X)^2)
        @test isequal(U(u), u)
        @test isequal(U((c * sec(X))^m * (a + b * sec(X)^2)), (c * csc(X + P))^m * (a + b * csc(X + P)^2))
    end
    @test isequal(U(csc(X) * (a + b * csc(X)^2)^2), -sec(X + P) * (a + b * sec(X + P)^2)^2)
    # F' = f on (0, π/2), where these are real (the shifted forms had the wrong sign there)
    for u in ((2 + 3csc(X)^2) / sqrt(csc(X)), cos(X)^(3//2) * (1 + sec(X))^2,
              (1 + csc(X)) * (2 + csc(X) + csc(X)^2) / sqrt(csc(X)))
        r = S.integrate(u, X; timeout = 60)
        @test r !== nothing && !occursin("π)", string(r))
        @test r !== nothing && S._verify(r, u)
    end
    # these were unevaluated before
    for u in (csc(X)^2 / (a + b * sec(X)), sin(X)^2 / (a + b * cos(X)), sqrt(a + b * csc(X)^2))
        r = S.integrate(u, X; timeout = 60)
        @test r !== nothing && S._verify(r, u)
    end
end

@testset "Exponent" begin
    X = S.X
    @syms a c d e f
    E = S.FUNCS["Exponent"]
    @test E(3X^2 + X + 1, X) == 2
    @test E(sqrt(X) + X^2, X) == 2                      # not a polynomial: the largest power
    @test E(sqrt(X) + 1, X) == 1//2
    @test E(Sym(5), X) == 0
    @test_throws S.OSRError E(sin(X) + X, X)
    # 4.7.6 #85: F^(c x^2 + a) sin(e x + d), through 4.7.7 #42 and 2.3 #104
    u = f^(c * X^2 + a) * sin(e * X + d)
    r = S.integrate(u, X; timeout = 60)
    @test r !== nothing && S._verify(r, u)
end

@testset "HypergeometricPFQ" begin
    X = S.X
    @syms b c
    f = S.FUNCS["HypergeometricPFQ"](Any[Sym(1), Sym(1)], Any[Sym(3) / 2, Sym(2)], b^2 * X^2)
    @test isequal(f, SymJ.apply_function(:HypergeometricPFQ, Sym[2, 2, 1, 1, Sym(3) / 2, 2, b^2 * X^2]))
    # value (2F2(1, 1; 3/2, 2; z) = sum of (1)_k (1)_k / ((3/2)_k (2)_k) z^k / k!)
    z = (0.5 * 0.75)^2
    v = sum(k -> prod(1.0 + j for j in 0:k-1; init = 1.0)^2 / (prod(1.5 + j for j in 0:k-1; init = 1.0) *
        prod(2.0 + j for j in 0:k-1; init = 1.0)) * z^k / factorial(big(k)), 0:30)
    @test S._num(subs(f, b => 1//2, X => 3//4), true) ≈ Float64(v)
    # d/dz pFq(a; b; z) = (∏a/∏b) pFq(a + 1; b + 1; z)
    @test isequal(diff(f, X), 2 * SymJ.apply_function(:HypergeometricPFQ, Sym[2, 2, 2, 2, Sym(5) / 2, 3, b^2 * X^2]) * b^2 * X / 3)
    # 8.1: Int[E^(c + b^2 x^2) Erf[b x]] has a 2F2 in RUBI's answer
    u = exp(c + b^2 * X^2) * SymJ.apply_function(:erf, Sym[b * X])
    r = S.integrate(u, X; timeout = 60)
    @test r !== nothing && S._verify(r, u)
end

@testset "ExpandTrigExpand" begin
    X = S.X
    @syms c d
    w = S.FUNCS["ExpandTrigExpand"](X, sin, X, 1, 3, X)
    @test w.kind == SymJ.ADD && abs(S._value_at(w - X * sin(3X), X)) < 1e-12
    w = S.FUNCS["ExpandTrigExpand"](Sym(1), cosh, 2X, 2, 2, X)
    @test abs(S._value_at(w - cosh(4X)^2, X)) < 1e-10
    # 4.7.3 #361 and the hyperbolic form, through 4.7.6 #25 and 6.7.6 #25
    for u in (csc(X) * (d * X + c)^4 * sin(3X), csch(X) * (d * X + c)^2 * sinh(3X))
        r = S.integrate(u, X; timeout = 60)
        @test r !== nothing && S._verify(r, u)
    end
end

@testset "small utilities: Atan2, Divides, PerfectSquareQ, Quotient, Binomial, ..." begin
    X = S.X
    @syms a b c d
    F = S.FUNCS
    # ArcTan[x, y], in each quadrant
    for (x0, y0) in ((2, 3), (-2, 3), (-2, -3), (2, -3))
        @test N(F["Atan2"](Sym(x0), Sym(y0))) ≈ atan(y0, x0)
    end
    @test iszero(F["Atan2"](Sym(2), Sym(0)))
    @test isequal(F["Divides"](a, a * X, X), false) && isequal(F["Divides"](X, a * X, X), a)
    @test F["PerfectSquareQ"](Sym(9 // 4)) && !F["PerfectSquareQ"](Sym(2)) && F["PerfectSquareQ"](expand((X + a)^2))
    @test isequal(F["Quotient"](Sym(7), Sym(2)), Sym(3)) && isequal(F["Binomial"](Sym(5), Sym(2)), Sym(10))
    @test isequal(F["Factorial"](Sym(5)), Sym(120))
    # (a + b x)! stays SymJ's factorial; 8.6 #233 through RUBI's rule for it
    @test isequal(F["Factorial"](a + b * X), factorial(a + b * X))
    u = S.read_osr(Any["Multiply", Any["Power", Any["Factorial", Any["Add", "a", Any["Multiply", "b", "x"]]], "n"],
                       Any["PolyGamma", 0, Any["Add", 1, "a", Any["Multiply", "b", "x"]]]])
    r = S.integrate(u, X; rules = S.load_rules())
    @test r !== nothing && has(r, factorial(a + b * X)) && S._verify(r, u)
    @test length(S.load_rules().skipped) < 60
    # 4.7.7 #234, #244, through 4.1.5's rules for (a cos + b sin)^n
    for u in ((a * cos(d * X + c) + b * sin(d * X + c))^(3 // 2), 1 / sqrt(2cos(d * X + c) + 3sin(d * X + c)))
        r = S.integrate(u, X; timeout = 60)
        @test r !== nothing && S._verify(r, u)
    end
end

@testset "PolyLog, Gamma, ExpIntegralE of integer orders: elementary, as in Mathematica" begin
    X = S.X
    @syms a z
    PL = S.FUNCS["PolyLog"]
    @test isequal(PL(1, z), -log(1 - z))
    @test abs(S._value_at(PL(0, z) - z / (1 - z), z)) < 1e-12
    @test abs(S._value_at(PL(-2, z) - z * (1 + z) / (1 - z)^3, z)) < 1e-12
    @test isequal(PL(2, z), SymJ.apply_function(:li, Sym[2, z]))
    G = S.FUNCS["Gamma"]
    @test isequal(G(1, z), exp(-z)) && abs(S._value_at(G(3, z) - 2exp(-z) * (1 + z + z^2 / 2), z)) < 1e-12
    @test isequal(G(0, z), SymJ.apply_function(:gamma, Sym[0, z]))
    EE = S.FUNCS["ExpIntegralE"]
    @test abs(S._value_at(EE(-1, z) - exp(-z) * (1 + z) / z^2, z)) < 1e-12
    @test isequal(EE(1, z), SymJ.apply_function(:expint, Sym[1, z]))
    # 8.6 #13: Int[Gamma[1, a x]/x] is ExpIntegralEi[-a x]
    u = G(1, a * X) / X
    r = S.integrate(u, X; timeout = 60)
    @test r !== nothing && S._verify(r, u)
    # 8.8 #39: by parts down to PolyLog[1, a x^2], then the rules for logs
    u = X^4 * PL(3, a * X^2)
    r = S.integrate(u, X; timeout = 60)
    @test r !== nothing && S._verify(r, u)
end

@testset "ExpandIntegrand: partial fractions in a trig function (SmartApart)" begin
    X = S.X
    @syms a b c d e f
    EI = S.FUNCS["ExpandIntegrand"]
    s = sin(f * X + e)
    w = EI(d * X + c, s^2 / (b + a * s)^2, X)
    @test w.kind == SymJ.ADD && length(S._terms(w)) >= 3 && abs(S._value_at(w - (d * X + c) * s^2 / (b + a * s)^2, X)) < 1e-10
    # complex coefficients (a hyperbolic function as a trig one): i is kept as a symbol in apart
    v = sin(im * X)^2 / (im * b + a * sin(im * X))^2
    w = S._apart_kernel(v)
    @test w !== nothing && abs(S._value_at(w - v, X)) < 1e-10
    # 4.5.10 #41, 6.6.2 #48 (4.5.10 #12: Int[ExpandIntegrand[(c + d x)^m, sin^2/(b + a sin)^2, x]])
    for u in ((d * X + c) / (a + b * sec(f * X + e))^2, X / (a + b * csch(d * sqrt(X) + c))^2)
        r = S.integrate(u, X; timeout = 120)
        @test r !== nothing && S._verify(r, u)
    end
end

@testset "TrigSimplify: matches tried one at a time, under the deadline" begin
    X = S.X
    TS = S.FUNCS["TrigSimplify"]
    # sin(z)^2 v + u + w has 32,764 matches for such a sum (4.2.3.1 #455: 40 s, listed first)
    cs = [Sym(Symbol(:k, i)) for i in 1:13]
    u = cs[1] * sin(X)^2 + sum(cs[i] * X^i for i in 2:13) + sin(X)
    @test (@elapsed @test isequal(TS(u), u)) < 20
    st = S._new_call(S.load_rules(), nothing, -1.0)
    @test_throws S.TimedOut Base.ScopedValues.with(() -> TS(u), S._CALL => st)
end

@testset "TrigSimplify, InertTrigQ; 4.7.5's tan(v/2) substitution" begin
    X = S.X
    @syms a b
    TS = S.FUNCS["TrigSimplify"]
    @test isequal(TS(1 - sin(X)^2), cos(X)^2) && isequal(TS(a + cos(X)^2 + sin(X)^2), a + 1)
    for u in (1 / (csc(X) + sin(X)), sin(X)^2 / (1 + cos(X)), cos(X) * (1 + tan(X) + sec(X))^2, (a * cos(X)^2 + b * sin(X)^2)^3)
        w = TS(u)
        @test !isequal(w, u) && abs(S._value_at(w - u, X)) < 1e-10
    end
    @test !S.FUNCS["TrigSimplifyQ"](sin(X)^2 / (a + cos(X)))
    # coefficients free of trig functions of v (4.7.7 #798)
    @test !S.FUNCS["TrigSimplifyQ"](cos(X)^3 * sec(X)^2 * X * exp(sin(X)) - sec(X)^2 * sin(X) * exp(sin(X)))
    @test S.FUNCS["InertTrigQ"](sin) && S.FUNCS["InertTrigQ"](sin, csc) && !S.FUNCS["InertTrigQ"](sin, cos) &&
        !S.FUNCS["InertTrigQ"](sin(X)) && !S.FUNCS["InertTrigQ"](sinh)
    # 4.7.2 #215, #250 (TrigSimplify); #205, #117, #294 (the tan(v/2) substitution). (Its
    # trials in Block have BLOCK_TIME seconds, and the first calls include compiling.)
    S.BLOCK_TIME[] = 60
    for u in (1 / (csc(X) + sin(X)), cos(X)^3 / (a * sin(X) + b * tan(X)), tan(X) / (cot(X) + csc(X)),
              sec(X)^2 / (a * cos(X) + b * sin(X)), cot(X) / (a * sin(X) + b * cos(X)))
        r = S.integrate(u, X; timeout = 60)
        @test r !== nothing && S._verify(r, u)
    end
    S.BLOCK_TIME[] = 5
    # #72 left to the rules after it: a fractional power (4.2.1.2 #58), and, after its time
    # in Block, complex coefficients (6.4.7 #50)
    @syms c d e
    @test !S.FUNCS["RationalFunctionOfTrigQ"](sqrt(e * sin(d * X + c)) * sin(d * X + c)^5 / (a + b * cos(d * X + c)), X)
    for u in (sqrt(e * sin(d * X + c)) * sin(d * X + c)^5 / (a + b * cos(d * X + c)), 1 / (coth(X)^3 + 1))
        r = S.integrate(u, X; timeout = 120)
        @test r !== nothing && S._verify(r, u)
    end
end

@testset "ExpandIntegrand: partial fractions in x^n, n a symbol (SmartApart)" begin
    X = S.X
    @syms a c d e n
    v = 1 / ((c * X^(2n) + a) * (e * X^n + d))
    w = S._apart_power(v)
    @test w !== nothing && w.kind == SymJ.ADD && abs(S._value_at(w - v, X)) < 1e-10
    @test S._apart_power(1 / (a + c * X^2)) === nothing        # numeric exponents: apart does it
    # 1.2.3.3 #45, #54 (1.2.3.3 #23 and #33: Int[ExpandIntegrand[(d + e x^n)^q (a + c x^(2n))^p, x]])
    for u in (v, (e * X^n + d)^2 / (c * X^(2n) + a)^3)
        r = S.integrate(u, X; timeout = 120)
        @test r !== nothing && S._verify(r, u)
    end
end

@testset "logs: IntegralFreeQ, FunctionOfLog, ExpandIntegrand in powers of the log's linear argument" begin
    X = S.X
    @syms a b c d e f g m n p q
    # ExpandIntegrand[(f + g x) (a + b log(c (d + e x)^n))^(5/2), x]: in powers of d + e x
    L = (a + b * log(c * (e * X + d)^n))^(5 // 2)
    w = S.FUNCS["ExpandIntegrand"]((g * X + f) * L, X)
    @test w.kind == SymJ.ADD && all(t -> !isequal(S.FUNCS["NonfreeFactors"](t, X) / L, X), S._terms(w))
    @test isequal(expand(w - (g * X + f) * L), SymJ.ZERO) || abs(S._value_at(w - (g * X + f) * L, X)) < 1e-10
    # 3.1.5 #238, 3.3 #416 (3.3 #50: log(c (d x^m)^n) as log(c d^n x^(m n))); 3.3 #118, #105
    for u in ((a + b * log(c * (d * X^m)^n))^2 * (e * X)^q, 1 / (a + b * log(c * (d * (f * X + e)^m)^n))^(5 // 2),
              L * (g * X + f), sqrt(a + b * log(c * (e * X + d)^n)) * (g * X + f)^2)
        r = S.integrate(u, X; timeout = 120)
        @test r !== nothing && S._verify(r, u)
    end
    # FunctionOfLog: {f(x), a x^n, n}, or false
    w = S.FUNCS["FunctionOfLog"](log(d + e * log(f * X^m)), X)
    @test w isa AbstractVector && isequal(w[1], log(d + e * X)) && isequal(w[2], f * X^m) && isequal(w[3], m)
    @test S.FUNCS["FunctionOfLog"](X * log(X), X) === false
    # cot(x + π/2) tan(x) is -tan(x)^2 in SimplifyIntegrand
    @test isequal(S.FUNCS["SimplifyIntegrand"](cot(X + SymJ.PI / 2) * tan(X), X), -tan(X)^2)
    # 3.5 #182 (by parts, then SimplifyIntegrand), 3.1.5 #173 (by parts, then FunctionOfLog)
    # 3.4 #123: x/log(c (a + b x)) after x -> x^2, a power of the log itself in powers of a + b x
    for u in (log(cos(X)) * sec(X)^2, (a + b * log(c * X^n)) / ((d + e * log(f * X^m)) * X), X^3 / log(c * (b * X^2 + a)))
        r = S.integrate(u, X; timeout = 120)
        @test r !== nothing && S._verify(r, u)
    end
end

@testset "_is_rational_in_x: x in a factor's exponent (exp(z) in a product)" begin
    X = S.X
    @syms a b c d e f
    @test !S._is_rational_in_x(a / (b + exp(2im * (e + f * X))))
    @test !S._is_rational_in_x(X * exp(f * X))
    @test S._is_rational_in_x(a * X^2 / (b + X)) && S._is_rational_in_x(exp(e) * X)
    # ExpandIntegrand keeps (d + e x)^-5 factored when nothing splits (2.1 #18 by 1.3.3 #11)
    @syms F
    @test isequal(S.FUNCS["ExpandIntegrand"](F^(c * (a + b * X)), (d + e * X)^(-5), X), F^(c * (a + b * X)) / (d + e * X)^5)
    # 4.3.10 #60: ExpandIntegrand of 4.3.10 #18's exponential form expanded, not one fraction
    u = (d * X + c)^2 / (a + b * tan(f * X + e))^2
    r = S.integrate(u, X; timeout = 120)
    @test r !== nothing && S._verify(r, u)
end

@testset "Inert trig rules only for integrands RUBI deactivates" begin
    X = S.X
    @syms a b
    # 4.1.0.2 #16, Int[(a sec)^m (b tan)^n] (b not in its FreeQ), took x^2 sec(x) tan(x) with
    # b = x^2 and gave sec(x): 5.5.2 #30, Int[asec(a + b x)^2] after 5.5.1 #3's u = asec(x)
    @test !S.FUNCS["FunctionOfTrigOfLinearQ"](X^2 * sec(X) * tan(X), X)
    for u in (X^2 * sec(X) * tan(X), asec(X)^2, asec(a + b * X)^2, X * asec(a + b * X))
        r = S.integrate(u, X; timeout = 60)
        @test r !== nothing && S._verify(r, u)
    end
    # the rules are still tried on a deactivated form: sec tan, (c + d x)^m sin
    @test isequal(S.integrate(sec(X) * tan(X), X), sec(X))
    r = S.integrate(X^2 * sin(a + b * X), X)
    @test r !== nothing && S._verify(r, X^2 * sin(a + b * X))
    @test count(S.load_rules().index.inert) > 1000
end

@testset "4.1.0.2 #16 only with b = 1 (OSR errata, b^n)" begin
    X = S.X
    @syms a
    # b, in neither the rule's FreeQ nor its result, took the rest of the product; OSR #22
    # replaces the rule by one with b^n (formerly a HOST_GUARDS entry, EqQ[b, 1])
    for u in (sec(X) * tan(X) / (sec(X)^2 + 1), X * sec(X^2)^2 * tan(X^2)^2, cot(X)^3 / (a + a * cos(X)),
              tan(X) / (1 + tan(X)^2)^(3 // 2))
        r = S.integrate(u, X; timeout = 60)
        @test r !== nothing && S._verify(r, u)
    end
    @test isequal(S.integrate(sec(X) * tan(X), X), sec(X))
    @test isequal(S.integrate(sec(X)^2 * tan(X), X), sec(X)^2 / 2)
end

@testset "dependent linear factors: 1.4.1 #74/#75 before 1.1.1.x" begin
    X = S.X
    @syms c
    @test S._dependent_linear(sqrt(c * X - 1) / (sqrt(1 - c * X) * (1 + c * X)))
    @test !S._dependent_linear(sqrt(1 - c * X) * sqrt(1 + c * X))
    @test !S._dependent_linear((X - 1)^2 * (1 - X))                   # integer powers
    # 1.1.1.3 #71 substituted sqrt(c x - 1)/sqrt(1 - c x), a constant, and gave an answer
    # with derivative 0 (from 7.2.5 #71)
    for u in (sqrt(c * X - 1) / (sqrt(1 - c * X) * (1 + c * X)), 1 / (sqrt(1 - c * X) * (1 + c * X) * sqrt(c * X - 1)))
        r = S.integrate(u, X; timeout = 60)
        @test r !== nothing && S._verify(r, u)
    end
end

@testset "unintegrable: unevaluated, as RUBI's expected result" begin
    R = S.load_rules()
    # 7.1.4b #42: RUBI's expected result is Unintegrable[sqrt(d + e x^2) asinh(c x), x]
    u = Any["Multiply", Any["Sqrt", Any["Add", "d", Any["Multiply", "e", Any["Power", "x", 2]]]], Any["Asinh", Any["Multiply", "c", "x"]]]
    @test first(S._run_problem(u, R, 10.0; expected = Any["Unintegrable", u, "x"])) === :unintegrable
    @test first(S._run_problem(u, R, 10.0; expected = Any["CannotIntegrate", u, "x"])) === :unintegrable
    @test first(S._run_problem(u, R, 10.0)) === :unevaluated
    @test S._rubi_unintegrable(Any["Add", Any["Multiply", 2, "x"], Any["Unintegrable", "u", "x"]])
    @test !S._rubi_unintegrable(Any["Power", "x", 2])
end

@testset "active Tan/Cot of an imaginary product, as Mathematica evaluates them" begin
    X = S.X
    F = S.FUNCS
    @test isequal(F["Tan"](im * X), im * tanh(X))
    @test isequal(F["Cot"](2im * X), -im * coth(2X))
    @test isequal(F["Tan"](X), tan(X))
    @test isequal(F["tan"](im * X), tan(im * X))                  # inert: kept
    # 4.7.5 #34's substitution for cos(tanh(x)) is then tanh(x) (6.3.2 #201-#203, 6.4.2 #180)
    @syms a b
    for u in (cos(tanh(X)), cos(tanh(a + b * X))^2, cos(coth(X)))
        r = S.integrate(u, X; timeout = 60)
        @test r !== nothing && S._verify(r, u)
    end
end

@testset "GeneralizedTrinomialQ of a polynomial not written as a sum of monomials" begin
    X = S.X
    F = S.FUNCS
    u = 1 - (1 - X^2)^3                                   # 3x^2 - 3x^4 + x^6
    @test F["GeneralizedTrinomialQ"](u, X)
    @test !F["GeneralizedTrinomialMatchQ"](u, X)          # so 1.4.2 #26 expands it
    @test F["GeneralizedTrinomialMatchQ"](expand(u), X)
    # 1.2.4.2 #125, #128 and Charlwood #44
    for f in (1 / sqrt(u), sqrt(u), sin(X) / sqrt(1 - sin(X)^6))
        r = S.integrate(f, X; timeout = 60)
        @test r !== nothing && S._verify(r, f)
    end
end

@testset "derivatives of symbolic and negative order" begin
    X = S.X
    @syms m
    f = SymJ.SymFunction(:f)
    d = S._fderiv(f, m, X)                                 # f^(m)(x)
    @test S._fderiv_parts(d) !== nothing && isequal(S._fderiv_parts(d)[1], m)
    @test isequal(diff(d, X), S._fderiv(f, m + 1, X))
    @test isequal(diff(S._fderiv(f, -1, X), X), f(X))      # f^(-1), an antiderivative
    @test isequal(S._fderiv(f, Sym(2), X), diff(f(X), X, 2))
    # read from OSR: Derivative[m][f][x], and 8.10 #80 integrated and checked
    u = S.read_osr(Any["Apply", Any["Apply", Any["Derivative", "m"], Any["List", "f"]], Any["List", "x"]])
    @test isequal(u, d)
    R = S.load_rules()
    t = only(filter(x -> x["id"] == 80, S.JSON.parsefile(joinpath(S.rules_dir(), "tests/8-special/8.10-Formal-derivatives.json"))["tests"]))
    @test first(S._run_problem(t["expression"], R, 30.0; expected = t["expected_result"])) === :verified
end

@testset "ExpandIntegrand: partial fractions in a power F^v (RUBI's u (a + b F^v)^m (c + d F^v)^n)" begin
    X = S.X
    E = S.FUNCS["ExpandIntegrand"]
    @syms a b c d f
    y = f^(c + d * X)
    u = y * X^2 / ((a + b * y) * (a + 1 + b * y))
    r = E(u, X)
    @test r.kind == SymJ.ADD && iszero(simplify(r - u))
    @test isequal(S._expand_exp_linear(X / (1 + exp(2X))), nothing)   # a quadratic in exp(x)
    @test isequal(S._expand_exp_linear(exp(X) * X), nothing)          # no denominator
    # 5.4.1 #225, 7.4.1 #291 and #292 (acot and acoth of a + b f^(c + d x), by parts)
    R = S.load_rules()
    for (file, id) in (("5-inverse/5.4-inverse/5.4.1-Inverse-cotangent-functions.json", 225),
                       ("7-inverse/7.4-inverse/7.4.1-Inverse-hyperbolic-cotangent-functions.json", 291))
        t = only(filter(x -> x["id"] == id, S.JSON.parsefile(joinpath(S.rules_dir(), "tests", file))["tests"]))
        @test first(S._run_problem(t["expression"], R, 60.0; expected = t["expected_result"])) === :verified
    end
end

@testset "polynomial × exponential: deep by-parts recursion, rules skipped by the index" begin
    X = S.X
    R = S.load_rules()
    ix = R.index
    # 1.1.1.6 #5 (Px (a+bx)^m (c+dx)^n (e+fx)^p, PolyQ[Px]) only matches what is algebraic in x
    i = findfirst(r -> occursin("1.1.1.6-", r.file) && r.id == 5, R.rules)
    @test ix.algebraic[i]
    @test !ix.algebraic[findfirst(r -> occursin("2.3-Misc", r.file) && r.id == 3, R.rules)]
    @test S._transcendental(X^2 * exp(-X)) && S._transcendental(1 / (1 + sin(X))) && !S._transcendental(X^2 + sqrt(X))
    # 1.1.1.4 #42, four linear factors: at most four factors
    @test ix.maxfactors[findfirst(r -> occursin("1.1.1.4-", r.file) && r.id == 42, R.rules)] == 4
    # 2.1's by-parts rule nests one Int per degree: x^91 needs depth 91
    for f in (X^91 * exp(-X), prod((X - i)^i for i in 1:6) * exp(-X))
        r = S.integrate(f, X; timeout = 120)
        @test r !== nothing && iszero(expand(diff(r, X) - f))
    end
end

@testset "EqQ: a numerically zero difference of large terms is not 'nonzero'" begin
    X = S.X
    # 1.2.1.5 #48's guard after #54, on 1/(sqrt(3 - x + 2x^2) (2 + 3x + 5x^2)^3): terms
    # ~ 10^17, a value ~ 10 in floating point; it is 0
    h = 247732375 * sqrt(Sym(2)) / 4 - Sym(373112575) / 4
    g = -310422475 * sqrt(Sym(2)) / 2 + Sym(868577325) / 4
    @test S.FUNCS["EqQ"](h^2 - 2g * h - g^2, Sym(0))
    @test !S.FUNCS["EqQ"](h^2 - 2g * h - g^2 + 1, Sym(0))
    f = 1 / (sqrt(3 - X + 2X^2) * (2 + 3X + 5X^2)^3)       # 1.2.1.5 #85
    r = S.integrate(f, X; timeout = 60)
    @test r !== nothing && S._verify(r, f)
end

@testset "EqQ: a numeric test first (Float64, confirmed to 256 bits)" begin
    X = S.X
    @syms a b c d
    h = 247732375 * sqrt(Sym(2)) / 4 - Sym(373112575) / 4
    g = -310422475 * sqrt(Sym(2)) / 2 + Sym(868577325) / 4
    e = (h^2 - 2g * h - g^2) * (a + X)                    # zero, cancellation inside a product
    @test S.FUNCS["EqQ"](e, Sym(0))
    @test S.FUNCS["NeQ"](e + a // 10^20, Sym(0))
    @test S.FUNCS["EqQ"]((a + b)^2, a^2 + 2a * b + b^2) && !S.FUNCS["EqQ"]((a + b)^2, a^2 + b^2)
    # 8.3 #120, E_{-3}(a + b x)/(c + d x): 2.3 #105's EqQ on each split of a sum
    f = S.read_osr(Any["Multiply", Any["ExpIntegralE", -3, Any["Add", "a", Any["Multiply", "b", "x"]]],
                        Any["Power", Any["Add", "c", Any["Multiply", "d", "x"]], -1]])
    r = S.integrate(f, X; timeout = 120)
    @test r !== nothing && S._verify(r, f)
end

@testset "sums whose terms' integrals are not elementary: their leftover integrals cancel" begin
    X = S.X
    @syms a b c
    # 6.2.1 #71: by parts, x/cosh^(3/2) leaves -Int[x sqrt(cosh)], which the other term
    # cancels; 4.1.13 #5-like, the derivative of -sin(q)/x: Int[cos(q)/x] cancels likewise
    q = a + b * X + c * X^2
    for f in (X / cosh(X)^(3 // 2) + X * sqrt(cosh(X)),
              sin(q) / X^2 - b * cos(q) / X - 2c * cos(q))
        r = S.integrate(f, X; timeout = 120)
        @test r !== nothing && S._verify(r, f)
    end
    # a term alone still has no antiderivative from the rules
    @test S.integrate(X * sqrt(cosh(X)), X; timeout = 60) === nothing
    # a rule called outside an integration leaves the shared default state alone
    @test S._NO_CALL.cand === nothing && isempty(S._NO_CALL.partial)
end

@testset "leftover integrals: csch (trig of i x), coefficients that are zero" begin
    X = S.X
    # 6.6.1 #13: csch(x) = i csc(ix); x/csch^(3/2) reaches Int(x/sqrt(sin(ix))) by parts in
    # 4 steps, sqrt(csch) x in 3, and the coefficients cancel only once shown to be zero
    f = X / csch(X)^(3 // 2) + X * sqrt(csch(X)) / 3
    r = S.integrate(f, X; timeout = 120)
    @test r !== nothing && S._verify(r, f)
    # _zero_ints: an integral with a zero coefficient goes, one with another stays
    I1 = S._inert_int(X / sqrt(sin(im * X)))
    y = im * csc(im * X)
    @test isequal(S._zero_ints(X + I1 * (sqrt(y) / 3 - im * csc(im * X) / (3 * sqrt(y)))), X)
    @test S._zero_ints(X + I1 * sqrt(y)) === nothing
end

@testset "(c x)^r split by SymJ (e^2 x^2 sqrt(e x)): taken out as RUBI's 9.1 #14 does" begin
    X = S.X
    @syms a b d e
    # 7.1.5 #237's integrand after 7.1.6 #2's substitution: 7.1.2's (d x)^m (a + b asinh(c x))^n
    # by parts needs (e x)^(5/2) whole; SymJ writes e^2 x^2 sqrt(e x)
    for f in ((e * X)^(5 // 2) * (a + b * asinh(X))^2, (e * X)^(-7 // 2) * (a + b * asinh(X))^2,
              S.read_osr(Any["Multiply", Any["ExpIntegralE", Any["Multiply", 5, Any["Power", 2, -1]], Any["Multiply", "b", "x"]],
                             Any["Power", Any["Power", Any["Multiply", "d", "x"], Any["Multiply", 5, Any["Power", 2, -1]]], -1]]))  # 8.3 #60
        r = S.integrate(f, X; timeout = 120)
        @test r !== nothing && S._verify(r, f)
    end
    # not a power of c x, or an integer power: nothing to take out
    @test S._frac_power_int(S._s(X^2 * sqrt(e + X)), 0) === nothing
    # inside a sum (1.1.3.2 #2974, #2971): (c x^3)^(∓3/2) is split too, and 1.1.3.2 #110's
    # substitution is made with (c x^3)^(1/2)/(c^(1/2) x^(3/2)) as a constant
    @syms c m
    for f in (sqrt(a + b / (c * X^3)^(3 // 2)) * (d * X)^m, sqrt(a + b * (c * X^3)^(3 // 2)) * (d * X)^m)
        r = S.integrate(f, X; timeout = 120)
        @test r !== nothing && S._verify(r, f)
    end
    @test S._frac_power_base(S._s(sqrt(a + b * sqrt(e + X)))) === nothing
end

@testset "SimplifyIntegrand: a polynomial that is a power of a linear one is factored" begin
    X = S.X
    @syms a b c d e m F
    # 2.1 #26: F^(c (a + b x))/Expand[(d + e x)^3]^m, by 9.3 #10, 9.3 #38 and 2.1's Gamma rule
    p = expand((d + e * X)^3)
    @test isequal(S._perfect_power_bases(S._s(p^m)), ((d + e * X)^3)^m)
    f = F^(c * (a + b * X)) / p^m
    r = S.integrate(f, X; timeout = 60)
    @test r !== nothing && S._verify(r, f)
    # not a perfect power, or an integer exponent: left alone
    @test isequal(S._perfect_power_bases(S._s(sqrt(1 + 2X + 2X^2))), S._s(sqrt(1 + 2X + 2X^2)))
    @test isequal(S._perfect_power_bases(S._s((1 + 2X + X^2)^3)), S._s((1 + 2X + X^2)^3))
    @test S._perfect_power(S._s(4 + 4X + X^2), X) !== nothing
end

@testset "ExpandTrigToExp: powers of sums of exponentials as RUBI's (Mathematica's Expand)" begin
    X = S.X
    @syms a
    E3 = S.FUNCS["ExpandTrigToExp"](exp(X), csc(X)^3 * cot(X), X)
    # (e^(ix) - e^(-ix))^-4 is e^(4ix) (e^(2ix) - 1)^-4, and the denominator is kept
    @test S._eq(E3, 8 * exp((1 + 3im) * X) / (exp(2im * X) - 1)^4 + 8 * exp((1 + 5im) * X) / (exp(2im * X) - 1)^4)
    @test length(S._terms(E3)) == 2 &&
          all(t -> isequal(SymJ.numer_denom(t)[2], S._s((exp(2im * X) - 1)^4)), S._terms(E3))
    # no sum in a denominator: as before
    @test isequal(S.FUNCS["ExpandTrigToExp"](exp(X), sinh(X)^2, X), S._s(exp(3X) / 4 - exp(X) / 2 + exp(-X) / 4))
    # 5.6.2 #41: e^acsc(a x) x^2, by 5.5.2 #18 to e^x csc(x)^3 cot(x)
    f = exp(acsc(a * X)) * X^2
    r = S.integrate(f, X; timeout = 120)
    @test r !== nothing && S._verify(r, f)
end

@testset "ExpandIntegrand: 1/(a x^n + b sqrt(c + d x^(2n))) rationalized, as RUBI's" begin
    X = S.X
    s = sqrt(X^2 + 1)
    # Welz #4: each factor of the power, (2x - sqrt(x^2 + 1))^2/(3x^2 - 1)^2
    u = S._s(1 / (s + 2X)^2)
    v = S._rationalize_sqrt_denominator(u)
    @test v !== nothing && S._eq(v, u) && !SymJ.has(SymJ.numer_denom(v)[2], s)
    for f in (u, sqrt(1 - X^2) / (sqrt(1 - X^2) + X))        # Welz #4, Charlwood #26
        r = S.integrate(f, X; timeout = 120)
        @test r !== nothing && S._verify(r, f)
    end
    # a constant instead of a x^n (RUBI's case needs the power of x), or sqrt(c + d x^3)
    @test S._rationalize_sqrt_denominator(S._s(1 / (1 + sqrt(1 - X^2)))) === nothing
    @test S._rationalize_sqrt_denominator(S._s(1 / (X + sqrt(1 + X^3)))) === nothing
end

@testset "ExpandIntegrand: x^m/(a + b x^n + c x^(2n)) over Rt(b^2 - 4ac, 2), as RUBI's" begin
    X = S.X
    Q = X^4 - 2X^2 + 2
    for f in (X / Q, 1 / Q, X^3 / Q, 1 / Q^2)
        v = S._split_trinomial(S._s(f))
        @test v !== nothing && length(S._terms(v)) >= 2 && S._eq(v, f)
    end
    @test S._split_trinomial(S._s(X^2 / Q)) === nothing        # m = n, p = -1: not this case
    @test S._split_trinomial(S._s(1 / (X^4 + 1))) === nothing  # a binomial
    @test S._split_trinomial(S._s(X^4 / Q)) === nothing        # m ≥ 2n
    # with a square root (ExpandIntegrand[u v^p]): the square root times each term
    s = sqrt(X^2 + X - 1)
    u = S._s(X * s / Q)
    v = S.FUNCS["ExpandIntegrand"](u, X)
    @test v.kind == SymJ.ADD && length(S._terms(v)) == 2 && S._eq(v, u)
    # Bondarenko #13, #14, #30 (after x = t^2 - 1)
    for f in (sqrt(X + sqrt(X + 1)) / (sqrt(X + 1) * (X^2 + 1)), sqrt(X + sqrt(X + 1)) / (X^2 + 1),
              log(X + sqrt(X + 1)) / (X^2 + 1))
        r = S.integrate(f, X; timeout = 120)
        @test r !== nothing && S._verify(r, f)
    end
end

@testset "ExpandLinearProduct: u in powers of a + b x, as RUBI's" begin
    X = S.X
    @syms a b c d e
    F = exp(e / (d * X + c))
    v = S.FUNCS["ExpandLinearProduct"](F, (b * X + a)^2, c, d, X)
    @test v.kind == SymJ.ADD && length(S._terms(v)) == 3 && S._eq(v, (b * X + a)^2 * F)
    @test all(t -> !SymJ.has(S._s(t / F), b * X + a), S._terms(v))   # (c + d x)^k, not (a + b x)
    # a = 0 too (_linear_powers leaves it out)
    w = S.FUNCS["ExpandLinearProduct"](F, X^2 + 1, Sym(0), d, X)
    @test S._eq(w, (X^2 + 1) * F)
    # its rules now load
    R = S.load_rules()
    @test !any(s -> occursin("ExpandLinearProduct", s.reason), R.skipped)
    # 2.3 #403
    f = (b * X + a)^2 * F
    r = S.integrate(f, X; timeout = 120)
    @test r !== nothing && S._verify(r, f)
end

@testset "SimplifyIntegrand: a square root cleared from a denominator by its conjugate, as Simplify" begin
    X = S.X
    s = sqrt(X^2 - X)
    # u'/u for u = 4s + 4x - 1: (4x - 1)^2 - 16 s^2 = 8x + 1
    u = S._s(X^4 * (2 * (2X - 1) / s + 4) / (4s + 4X - 1))
    v = S._rationalize_conjugate(u)
    @test v !== nothing && S._eq(v, u) && S.leafcount(v) <= S.leafcount(u)
    @test v !== nothing && !any(f -> f.kind == SymJ.ADD && SymJ.has(f, s), S._factors(SymJ.numer_denom(v)[2]))
    # not when the degree doesn't drop, (x + 1)^2 - 4(x^2 - x), nor with two square roots
    @test S._rationalize_conjugate(S._s(1 / (2s + X + 1))) === nothing
    @test S._rationalize_conjugate(S._s(sqrt(X + 1) / (4s + 4X - 1))) === nothing
    # 3.5 #101-#104, #106, #107
    L = log(4 * sqrt(X * (X - 1)) + 4X - 1)
    for f in (X^3 * L, X^2 * L, X * L, L, L / X^2, L / X^3)
        r = S.integrate(f, X; timeout = 120)
        @test r !== nothing && S._verify(r, f)
    end
end

@testset "ExpandTrig: u times v's partial fractions in one trig function, as RUBI's" begin
    X = S.X
    @syms a b e
    E = S.FUNCS["ExpandTrig"]
    u, v = sqrt(cos(X)), S._s(sin(X)^2 / (b + a * sin(X))^2)
    w = E(u, v, X)
    @test w.kind == SymJ.ADD && length(S._terms(w)) == 3 && S._eq(w, u * v)
    @test all(t -> SymJ.has(t, u), S._terms(w))
    @test length(S._terms(E(v, X))) == 3
    @test S._eq(E(u, (a + b * sin(X))^2, X), u * (a + b * sin(X))^2)   # no denominator: expanded
    # 4.5.1.3 #245, #246, #244
    for f in (sqrt(e * sin(X)) / (a + b * sec(X))^2, 1 / ((a + b * sec(X))^2 * sqrt(e * sin(X))),
              (e * sin(X))^(3 // 2) / (a + b * sec(X))^2)
        r = S.integrate(f, X; timeout = 120)
        @test r !== nothing && S._verify(r, f)
    end
end

@testset "ExpandIntegrand: a sum kept, its powers multiplied out, as RUBI's" begin
    X = S.X
    @syms a b p d e
    E = S.FUNCS["ExpandIntegrand"]
    g = (a + b * X^4)^p
    w = S._s(1 / (1 - X^4) + X^2 / (1 - X^4))          # 1/(1 - x^2), as 1.2.2.3 #55 writes it
    for (j, n) in ((1, 2), (2, 3), (3, 4))
        v = E(g, w^j, X)
        @test v.kind == SymJ.ADD && length(S._terms(v)) == n && S._eq(v, g * w^j)
    end
    @test S._expand_sum_power(S._s((1 + X)^2)) === nothing          # a polynomial
    @test S._expand_sum_power(S._s(1 / (1 - X^2))) === nothing      # not a sum
    # 4.1.7 #423, #424 and what they reduce to
    for f in (g / (1 - X^2), g / (d + e * X^2)^2, (a + b * sin(X)^4)^p * sec(X), (a + b * sin(X)^4)^p * sec(X)^3)
        r = S.integrate(f, X; timeout = 120)
        @test r !== nothing && S._verify(r, f)
    end
end

@testset "SplitProduct, SumBaseQ: 1/(a + b x^4) and x^2/(a + b x^4) over the reals" begin
    X = S.X
    @syms a b c
    F = S.FUNCS
    R = S.load_rules()
    @test !any(s -> occursin("SumBaseQ", s.reason), R.skipped)
    atom(u) = F["AtomQ"](F["SplitProduct"](S.FuncName("SumBaseQ"), S._s(u)))
    @test atom(a) && atom(2a * b^2) && atom((a + b)^2)
    @test !atom(a + b) && !atom(2 * (a + b)) && !atom(a * (a + b)^3)
    v, w = F["SplitProduct"](S.FuncName("SumBaseQ"), S._s(c * (a + b)))
    @test S._eq(v, a + b) && S._eq(w, c)
    # RemoveContent: the sign of a polynomial with both ends negative
    rc = u -> F["RemoveContent"](S._s(u), X)
    @test isequal(rc(-X^2 + a * X - 1), S._s(X^2 - a * X + 1)) && isequal(rc(-X^2 - sqrt(a)), S._s(X^2 + sqrt(a)))
    @test isequal(rc(X - 1), S._s(X - 1)) && isequal(rc(1 - X^2), S._s(1 - X^2)) && isequal(rc(b * (X - 1)), S._s(X - 1))
    # 1.1.3.1 #53, 1.1.3.2 #89: no hypergeometric function, and real at real x
    for f in (1 / (X^4 + 1), X^2 / (X^4 + 1), 1 / (2 + 3X^4), 1 / (a + b * X^4), 1 / sqrt(tan(X)))
        r = S.integrate(f, X; timeout = 120)
        @test r !== nothing && !occursin("₂F₁", string(r)) && S._verify(r, f)
    end
    r = S.integrate(1 / (X^4 + 1), X)
    @test all(t -> isreal(SymJ.N(subs(r, X => Sym(t)))), (-2, 0, 1 // 2, 3))
end

@testset "RationalFunctionExpand: f(x) x^m/(a + c x^n) over Rt[-a c, 2], n even" begin
    X = S.X
    @syms a b c d e f
    E = S.FUNCS["RationalFunctionExpand"]
    for u in (atanh(X) * X / (X^4 + 1), atan(c * X) * X / (a + b * X^4), atanh(X) / (X^4 + 2), atanh(X) * X^5 / (X^8 + 1))
        v = E(S._s(u), X)
        @test v.kind == SymJ.ADD && length(S._terms(v)) == 2 && S._eq(v, u)
    end
    sp = u -> S._split_even_binomial(S._s(u))
    @test sp(X / (X^4 + 1)) === nothing                        # rational
    @test sp(atanh(X) * X^2 / (X^4 + 1)) === nothing           # m = n/2
    @test sp(atanh(X) * X / (X^4 + X + 1)) === nothing && sp(atanh(X) / (X^3 + 1)) === nothing
    @test sp(atanh(X) / (X^2 + 1)) === nothing && sp(atanh(X) / ((X + 2) * (X^4 + 1))) === nothing
    # 6.3.1 #16, #17, #20 and the like
    for g in (atanh(X) * X / (X^4 + 1), b^2 * sqrt(b * tanh(f * X + e)) * (d * X + c) * tanh(f * X + e)^2,
              (d * X + c) / (b * tanh(f * X + e))^(3//2), X * sqrt(tan(X)), X * coth(X)^(3//2))
        r = S.integrate(g, X; timeout = 120)
        @test r !== nothing && !S._has_int(r) && S._verify(r, g)
    end
end

@testset "SumSimplerQ, as RUBI's" begin
    X = S.X
    @syms a b c d e f m n F
    Q = (u, v) -> S.FUNCS["SumSimplerQ"](S._s(u), S._s(v))
    @test Q(-2, 1) && !Q(-1, 1) && Q(1, -1) && Q(2, -2) && !Q(1, -2) && !Q(0, -1) && !Q(3, 0)
    @test Q(m - 1, 1) && Q(m - 2, 1) && Q(m - 5//2, 1) && Q(m - 1, 2) && !Q(m, 1) && !Q(m + 1, 1)
    @test Q(m + 2, -1) && Q(m + 1, -1) && !Q(m - 1, -1) && !Q(m, 0)
    @test Q(m - 1//2, 1) && !Q(m + 1//2, -1) && !Q(m - 1//3, 1)       # -1/2 only for a negative term
    @test Q(-n - 2, n) && Q(m + n, -n) && Q(-2m + 3, m) && !Q(n - 2, n) && !Q(m, n)
    @test Q(m + n, -n - 1) && !Q(m, -n - 1)                           # v's rational term aside
    # 4.7.6 #31: by parts, after which the integrals with no antiderivative cancel
    E = F^(c * (a + b * X))
    u = f * E * (f * X)^(m - 2) * (e * X * cos(d + e * X) + (m - 1 + b * c * X * log(F)) * sin(d + e * X))
    r = S.integrate(u, X; timeout = 120)
    @test r !== nothing && !S._has_int(r) && S._verify(r, u)
end

@testset "1/(A + β sqrt(Q)), Q quadratic" begin
    X = S.X
    num(e, z) = ComplexF64(S._num(subs(e, X => Sym(z)), true))
    q(e) = S._expand_root_denominator(S._s(e))
    @test q(1 / (1 + sqrt(1 - X^2))) === nothing && q(X / (2 + sqrt(1 - X^2))) === nothing && q(asin(X) / (2 + sqrt(1 - X^2))) === nothing
    @test q(1 / (X + sqrt(1 - X^2))) === nothing && q(1 / (1 + sqrt(1 - X))) === nothing && q(1 / sqrt(1 - X^2)) === nothing
    @test S._eq(q(1 / (2 + sqrt(1 - X^2))), (2 - sqrt(1 - X^2)) / (3 + X^2))
    # Charlwood #14, 1.3.2 #649, #673, #796, Timofeev #259, #287 and others; (a, b) around
    # the zero of A^2 - β^2 Q: no jump there, and a value (these have no pole)
    for (f, a, b, x0) in ((asin(X) / (1 + sqrt(1 - X^2)), -0.6, 0.5, 0.0), ((X^2 + X - 1) / (1 + sqrt(X^2 + 1)), -0.6, 0.5, 0.0),
                          (sqrt(2X^2 + 1) / (1 + sqrt(2X^2 + 1)), -0.6, 0.5, 0.0), ((X - 1) / (1 + sqrt(X^2 + 1)), -0.6, 0.5, 0.0),
                          ((4X - sqrt(1 - X^2)) / (5 + sqrt(1 - X^2)), -0.6, 0.5, 0.0), (1 / (1 + sqrt(X^2 + 2X + 2)), -1.6, 0.5, -1.0),
                          (asinh(X) / (1 + sqrt(X^2 + 1)), -0.6, 0.5, 0.0), (1 / (2 + sqrt(1 - X^2)), -0.6, 0.5, 0.0))
        r = S.integrate(f, X; timeout = 120)
        @test r !== nothing && !S._has_int(r) && S._verify(r, f)
        @test isfinite(num(r, x0))
        n = 400; h = (b - a) / n                        # Simpson's rule
        I = h / 3 * sum((k in (0, n) ? 1 : isodd(k) ? 4 : 2) * num(f, a + k * h) for k in 0:n)
        @test isapprox(num(r, b) - num(r, a), I; atol = 1e-8)
    end
    g = (sqrt(X^2 + X + 1) - 3X) / (sqrt(X^2 + X + 1) - 1)        # Timofeev #290
    r = S.integrate(g, X; timeout = 120)
    @test r !== nothing && !S._has_int(r) && S._verify(r, g)
end

@testset "SmartApart: a logarithm as the variable, x outside it a parameter" begin
    X = S.X
    L = log(X)
    # Bronstein #13: partial fractions in log(x), x a parameter
    u = S._s((2L^2 - L - X^2) / (L^3 - X^2 * L))
    v = S._apart_kernel(u)
    @test v !== nothing && length(S._terms(v)) == 3 && S._eq(v, u)
    @test any(t -> isequal(t, S._s(1 / L)), S._terms(v))
    r = S.integrate(u, X; timeout = 120)
    @test r !== nothing && S._verify(r, u)
    # two kernels, or no kernel in a denominator: nothing
    @test S._apart_kernel(S._s(1 / (log(X) + sin(X)))) === nothing
    @test S._apart_kernel(S._s(X * log(X)^2)) === nothing
end

@testset "cycle key: a sum's content taken out after cancelling its coefficients" begin
    X = S.X
    @syms a b B C
    # 1.4.1 #2 then 1.1.1.7 #11 come back to (a + b x)^2 times this, times a constant
    w = S._s((B * a * b - C * a^2) / a + C * b * X)
    w7 = S._s(7 * (B * a * b - C * a^2) / a + 7 * C * b * X)
    @test isequal(S._cycle_key(S._s((a + b * X)^2 * w7)), S._cycle_key(S._s((a + b * X)^2 * w)))
    @test S._eq(S._primitive_sum(w7), w)
    F = "1-algebraic/1.1-binomial/1.1.1-linear/1.1.1.7-P(x)-(a+b-x)^m-(c+d-x)^n-(e+f-x)^p-(g+h-x)^q.json"
    for id in (16, 21)
        t = only(filter(t -> t["id"] == id, S.JSON.parsefile(joinpath(S.rules_dir(), "tests", F))["tests"]))
        u = S.read_osr(t["expression"])
        r = S.integrate(u, X; timeout = 120)
        @test r !== nothing && S._verify(r, u)
    end
end

@testset "ExpandIntegrand: u (a + b F^v)^m (c + d F^v)^n in partial fractions in F^v, as RUBI's" begin
    X = S.X
    @syms a b c d e
    E2 = exp(2im * (d + e * X))
    u = exp(c * (a + b * X))
    # 4.7.7 #12's integrand for 4.7.6 #24: -u - 6u/(E - 1) - 12u/(E - 1)^2 - 8u/(E - 1)^3
    w = S._s(u * (1 + E2)^3 / (1 - E2)^3)
    v = S._expand_exp_linear_powers(w)
    @test v !== nothing && length(S._terms(v)) == 4 && S._eq(v, w)
    f = S._s(u * cot(d + e * X)^3)                          # 4.7.6 #24
    r = S.integrate(f, X; timeout = 120)
    @test r !== nothing && S._verify(r, f)
    # no negative power: left to the other cases
    @test S._expand_exp_linear_powers(S._s(u * (1 + E2)^3)) === nothing
end

@testset "(a + b atan(c x))^p/(d + i c d x)^k: partial fractions over ℚ(i)" begin
    # 1 + i c x divides 1 + c^2 x^2: SymJ's apart divided by zero on ExpandIntegrand's
    # 1/((d + i c d x)^k (1 + c^2 x^2)), and 22 problems of 5.3.4 had no answer or timed out
    X = S.X
    F = "5-inverse/5.3-inverse/5.3.4-u-(a+b-arctan(c-x))^p.json"
    tests = S.JSON.parsefile(joinpath(S.rules_dir(), "tests", F))["tests"]
    # x^-1 and p = 1, k = 3; x^-1 and p = 2, k = 2; p = 3, k = 3
    for id in (63, 108, 125)
        u = S.read_osr(only(filter(t -> t["id"] == id, tests))["expression"])
        r = S.integrate(u, X; timeout = 120)
        @test r !== nothing && S._verify(r, u)
    end
end

@testset "inner substitutions: exponentials of exponentials, DerivativeDivides, Sin[I w]" begin
    X, F = S.X, S.FUNCS
    @syms a b n
    solved(u) = (r = S.integrate(u, X; timeout = 120); r !== nothing && S._verify(r, S._s(u)))
    # E^(x + E^x) is E^x E^(E^x), a function of E^x (2.3 #715, #716)
    @test F["FunctionOfExponentialQ"](exp(X + exp(X)), X)
    @test isequal(F["FunctionOfExponentialFunction"](exp(X + exp(X)), X), S._s(X * exp(X)))
    @test !F["FunctionOfExponentialQ"](exp(X + exp(X^2)), X) && !F["FunctionOfExponentialQ"](exp(X) * X, X)
    @test solved(exp(X + exp(X))) && solved(exp(X + exp(exp(X)) + exp(X)))
    # quotients free of x that cancel does not show, as RUBI's Simplify
    @test isequal(F["DerivativeDivides"](log(tan(X)), csc(X) * sec(X), X), Sym(1))
    @test isequal(F["DerivativeDivides"](log(tanh(X)), csch(2X), X), Sym(1 // 2))
    @test F["DerivativeDivides"](log(tan(X)), csc(X) * sec(X)^2, X) === false
    # EasyDQ[u x^m, x] is EasyDQ[u, x]
    @test F["EasyDQ"](a * X * cos(a * X) - sin(a * X), X)
    # values both small but not the same: not a constant
    @test S._numerically_constant(S._s(log(tan(X)) / log(tan(X))), X) && !S._numerically_constant(S._s(X^60), X)
    @test solved(log(tan(X)) / (sin(X) * cos(X)))                      # Stewart #301
    @test solved(X * sin(a * X) / (a * X * cos(a * X) - sin(a * X))^2) # 4.7.7 #592
    @test solved(log(1 + im * sqrt(1 - a * X) / sqrt(1 + a * X)) / (1 - a^2 * X^2))    # 3.5 #280
    # 4.7.5's substitutions for hyperbolic functions: Sin[I w] is I Sinh[w] (6.7.1 #1004, #1010)
    v, u = im * (a + b * X), exp(n * sinh(a + b * X)) * sinh(2a + 2b * X)
    @test S._eq(F["ActiveSin"](v, u), im * sinh(a + b * X)) && S._eq(F["ActiveCos"](v, u), cosh(a + b * X))
    @test isequal(F["ActiveSin"](im * X, sin(im * X) * tan(4im * X)), sin(im * X))     # written with sin: as it is
    @test solved(u) && solved(exp(n * cosh(a / 2 + b * X / 2)) * sinh(a + b * X))
end

@testset "N/(a + b x^n) (e + f x)^p over the binomial's roots, as RUBI's ExpandBinomial" begin
    X, F = S.X, S.FUNCS
    @syms a b c d e f m n p
    w = S._s(X^2 * (e + f * X)^n / (a + b * X^3))
    v = F["RationalFunctionExpand"](w, X)
    # compared by value: the sum over the cube roots does not simplify back
    same(v, w) = all(z -> isapprox(S._value_at(v, X, z), S._value_at(w, X, z); rtol = 1e-10),
                     (0.43 + 0.29im, 0.71 - 0.13im, -1.3 + 0.4im))
    @test length(S._terms(v)) == 3 && same(v, w)
    w = S._s((c + d * X) * (e + f * X)^n / (a + b * X^4))          # a numerator of two terms
    v = S._split_binomial_by_power(w)
    @test length(S._terms(v)) == 4 && same(v, w)
    # not for a rational power, two kinds of nonrational factors or a denominator not a binomial
    @test S._split_binomial_by_power(S._s(sqrt(e + f * X) / (a + b * X^3))) === nothing
    @test S._split_binomial_by_power(S._s(sin(X) * (e + f * X)^n / (a + b * X^3))) === nothing
    @test S._split_binomial_by_power(S._s((e + f * X)^n / (a + c * X + b * X^3))) === nothing
    for u in (X^5 * (e + f * X)^n / (a + b * X^3),                 # 1.3.2 #163, #170, #172, #201
              (e + f * X)^n / (X^2 * (a + b * X^3)),
              X^m * (e + f * X)^n / (a + b * X^3),
              X^3 * (c + d * X)^n / (a + b * X^4),
              (d + e * X)^m * log(c * (a + b * X^3)^p))            # 3.4 #206
        r = S.integrate(u, X; timeout = 120)
        @test r !== nothing && S._verify(r, S._s(u))
    end
end

@testset "powers of a linear function, written out" begin
    X, F = S.X, S.FUNCS
    @syms a b c d e
    v = a^3 + 3a^2 * b * X + 3a * b^2 * X^2 + b^3 * X^3
    q = c * d^2 + 2c * d * e * X + c * e^2 * X^2
    @test F["PowerOfLinearQ"](v, X) && !F["PowerOfLinearMatchQ"](v, X)
    @test isequal(F["NormalizePowerOfLinear"](v, X), S._s((a + b * X)^3))
    @test F["PowerOfLinearMatchQ"](2 * (a + b * X)^3, X)
    @test F["PowerOfLinearQ"](a + b * X, X) && F["PowerOfLinearMatchQ"](a + b * X, X)
    @test !F["PowerOfLinearQ"](v + 1, X) && !F["PowerOfLinearQ"](1 + X + X^2, X)
    @test isequal(S._join_linear_powers(S._s(1 / ((d + e * X)^2 * q))), S._s(1 / (c * (d + e * X)^4)))
    @test S._join_linear_powers(S._s(1 / ((d + a * X)^2 * q))) === nothing
    # the whole exponent only in the rule for F^(a + b v): a + b F^v elsewhere is kept
    r = Dict{String,Any}("pattern" => Any["Power", Any["Add", "a.", Any["Multiply", "b.", Any["Power", "F_", "v_"]]], "p."],
        "constraints" => Any[Any["PowerOfLinearMatchQ", "u", "x"]], "result" => Any["Add", "a", Any["Multiply", "b", "u"]])
    @test S._whole_exponent_rule(r) === r
    @syms F0 n
    u = 1 / ((a + b * (F0^(c + d * X))^n) * (d * X + e))        # RUBI: unintegrable (2.2 #50)
    r = S.integrate(u, X; timeout = 120)
    @test r === nothing || S._verify(r, S._s(u))
    # 1.2.1.2 #1005, #1015, #1028; 2.3 #208, #212
    for u in (1 / ((d + e * X)^2 * q), 1 / ((d + e * X) * q^2), 1 / ((d + e * X)^2 * q^3), X^4 * exp(v), exp(v))
        r = S.integrate(u, X; timeout = 120)
        @test r !== nothing && S._verify(r, S._s(u))
    end
end

@testset "rational functions over roots: polynomials in u over a + b u^n, sums of two cubes" begin
    X, F = S.X, S.FUNCS
    @syms a b c
    same(v, w) = all(z -> isapprox(S._value_at(S._s(v), X, z), S._value_at(S._s(w), X, z); rtol = 1e-10),
                     (0.43 + 0.29im, 0.71 - 0.13im, -1.3 + 0.4im))
    # 9.3-M#58's expansion
    w = (X - 1) / (2 - X^4)
    v = F["ExpandOverRoots"](w, X)
    @test length(S._terms(v)) == 4 && same(v, w)
    @test isequal(F["ExpandOverRoots"](S._s(X / (2 - X^2)), X), F["ExpandIntegrand"](S._s(X / (2 - X^2)), X))
    # 1.3.3 #14's, for x^m times a polynomial, m from -2 to 4 and above the denominator's degree
    Q = 27a^3 + 27a^2 * b * X^2 + 27a^2 * c * X^3 + 9a * b^2 * X^4 + b^3 * X^6
    for u in (X^4, X^3, X^2, X, Sym(1), 1 / X, 1 / (2X^2), (1 + X) / X^2, X^7)
        @test same(F["ExpandOverCubes"](u, Q, X), u / Q)
    end
    # 1.3.1 #387, #391, #136, #140, #141
    for u in (X^2 / (2 - (1 + X^2)^4), (1 - X^2) / (a + b * (1 - X^2)^4), X^4 / Q, 1 / Q, 1 / (X * Q))
        r = S.integrate(u, X; timeout = 120)
        @test r !== nothing && S._verify(r, S._s(u))
    end
    # c = 0: a cube of a binomial, not this rule's
    u = 1 / (1 + 3X^2 + 3X^4 + X^6)
    r = S.integrate(u, X; timeout = 120)
    @test r !== nothing && S._verify(r, S._s(u))
end

@testset "f(x)/(a + b x + c x^2) over the quadratic's roots, f transcendental" begin
    X, F = S.X, S.FUNCS
    @syms a b c d e
    q = a + b * X + c * X^2
    w = S._s(sin(d + e * X) / q)
    v = F["RationalFunctionExpand"](w, X)
    @test length(S._terms(v)) == 2
    @test all(z -> isapprox(S._value_at(v, X, z), S._value_at(w, X, z); rtol = 1e-10), (0.43 + 0.29im, -1.3 + 0.4im))
    # not without a function, with a root, or for a + c x^2
    @test S._split_quadratic_by_function(S._s(1 / q)) === nothing
    @test S._split_quadratic_by_function(S._s(sin(X) * sqrt(X) / q)) === nothing
    @test S._split_quadratic_by_function(S._s(sin(X) / (a + c * X^2))) === nothing
    # 4.7.7 #32, 6.2.5 #336, 5.4.1 #113, 7.3.4 #510, 7.3.5 #61
    for u in (sin(d + e * X) / q, cosh(d + e * X) / q, acot(d + e * X) / q, atanh(X) / q, atanh(d + e * X) / q)
        r = S.integrate(u, X; timeout = 120)
        @test r !== nothing && S._verify(r, S._s(u))
    end
end

@testset "ExpandIntegrand: a polynomial times (a + b x)^m F^v, in powers of a + b x" begin
    X, F = S.X, S.FUNCS
    @syms a b c d m n
    E = exp(-a - b * X)
    Γ(n, z) = subs(S.read_osr(Any["Gamma", "n0", "x"]), Sym(:n0) => n, X => z)
    v = F["ExpandIntegrand"](S._s((c + d * X)^2 * (a + b * X)^(n - 1) * E), X)
    @test length(S._terms(v)) == 3 && all(t -> !any(f -> isequal(f, X), S._factors(t)), S._terms(v))
    @test isapprox(S._value_at(v, X), S._value_at(S._s((c + d * X)^2 * (a + b * X)^(n - 1) * E), X); rtol = 1e-10)
    # not without a polynomial or the exponential, or for an integer power
    @test S._expand_power_times_exp(S._s((a + b * X)^n * E)) === nothing
    @test S._expand_power_times_exp(S._s(X * (a + b * X)^n)) === nothing
    @test S._expand_power_times_exp(S._s(X * E / (a + b * X))) === nothing
    # 8.6 #179, #180, #188, #191
    for u in ((c + d * X)^m * Γ(Sym(3), a + b * X), (c + d * X)^m * Γ(Sym(2), a + b * X),
            (c + d * X)^4 * Γ(n, a + b * X), (c + d * X) * Γ(n, a + b * X))
        r = S.integrate(u, X; timeout = 120)
        @test r !== nothing && S._verify(r, S._s(u))
    end
    # the value of a definite integral
    u = S._s((2 + 3X)^2 * Γ(Sym(5 // 2), 1 + 2X))
    r = S.integrate(u, X; timeout = 120)
    h = 1.9 / 2000
    @test r !== nothing && isapprox(S._value_at(r, X, 2.0 + 0im) - S._value_at(r, X, 0.1 + 0im),
        h * sum(S._value_at(u, X, 0.1 + (k - 0.5) * h + 0im) for k in 1:2000); rtol = 1e-5)
end

@testset "rules with a literal (b S)^(3/2), S = x or a trig function" begin
    X = S.X
    half(n) = Any["Multiply", n, Any["Power", 2, -1]]
    cosine = Any["cos", Any["Multiply", "f.", "x_"]]
    rule(p) = Dict{String,Any}("id" => 1, "pattern" => Any["Int", p, "x_symbol"], "constraints" => Any[], "result" => "b")
    power(n) = Any["Power", Any["Multiply", "b.", cosine], half(n)]
    root = Any["Power", Any["Multiply", "b_", cosine], half(1)]
    r = S._split_power_rule(rule(Any["Multiply", "u_", power(3)]))
    @test r["pattern"][2] == Any["Multiply", "u_", cosine, root] && r["result"] == Any["Multiply", Any["Power", "b", -1], "b"]
    r = S._split_power_rule(rule(Any["Multiply", "u_", Any["Power", power(5), -1]]))
    @test r["pattern"][2] == Any["Multiply", "u_", Any["Power", Any["Multiply", Any["Power", cosine, 2], root], -1]]
    @test r["result"] == Any["Multiply", Any["Power", "b", 2], "b"]
    # not for a symbolic power, sqrt(b S), or S^(3/2) alone
    @test S._split_power_rule(rule(Any["Power", Any["Multiply", "b.", cosine], "m_"])) === nothing
    @test S._split_power_rule(rule(power(1))) === nothing
    @test S._split_power_rule(rule(Any["Power", cosine, half(3)])) === nothing
    # 4.2.3.1 #443, #444, #447, #448 timed out, and with symbols
    @syms b c d
    for (p, q) in ((2, -3), (-2, -3), (-3, 2), (-3, -2))
        u = (1 + cos(c + d * X)) / (cos(c + d * X)^(3 // 2) * sqrt(p + q * cos(c + d * X)))
        w = S.integrate(u, X; timeout = 120)
        @test w !== nothing && S._verify(w, S._s(u))
    end
    u = (1 + sin(X)) / ((b * sin(X))^(3 // 2) * sqrt(-2 + 3sin(X)))
    w = S.integrate(u, X; timeout = 120)
    @test w !== nothing && S._verify(w, S._s(u))
end

@testset "a square root of a quadratic mixed in a denominator" begin
    X = S.X
    @syms a b
    val(v, z) = S._value_at(S._s(v), X, complex(z))
    # F(hi) - F(lo) is the integral: the derivative alone does not show a jump
    function same_integral(u, w, lo, hi; n = 4000)
        h = (hi - lo) / n
        isapprox(val(w, hi) - val(w, lo), h * sum(val(u, lo + (k - 0.5) * h) for k in 1:n); atol = 1e-5)
    end
    q, r = sqrt(1 - X^2), sqrt(1 + X^2)
    # 1.3.2 #598, #650, #669, #671, #725, #858, #882, Charlwood #4, #12
    for (u, lo, hi) in ((1 / (X + sqrt(3 - 2X - X^2))^3, 0.3, 0.95), ((-1 + X + X^2) / (1 + X + r), -1.1, 0.9),
            (1 / ((-5 - 4X) * q + 3 * (1 - X^2)), -0.5, 0.9), ((-1 + q) / q / (2 + X - 2q)^2, 0.2, 0.9),
            (X / (-X + sqrt(2X - X^2)), 1.2, 1.9), (-(X + 2r) / (X + X^3 + r), -0.3, 2.0), (1 / (1 / X + q), -0.9, 0.8),
            (log(1 + X * r), -0.5, 2.0), (atan(X + q), -0.8, 0.9))
        w = S.integrate(u, X; timeout = 120)
        @test w !== nothing && S._verify(w, S._s(u))
        @test w !== nothing && same_integral(S._s(u), w, lo, hi)
    end
    parts(u) = S._mixed_root_parts(S._s(u))
    regular(u) = S._conjugate_is_regular(parts(u)[3:6]...)
    @test regular(1 / (1 / X + q)) && regular(X / (-X + sqrt(2X - X^2)))
    @test !regular(1 / (1 + X + r)) && !regular(1 / (X + sqrt(3 - 2X - X^2)))      # a false zero at 0, at (√7 - 1)/2
    @test !regular(1 / (a + X + r))                                                # can't be told
    @test parts(1 / (X * r)) === nothing && parts(1 / (X + sqrt(1 + X^4))) === nothing && parts(X + r) === nothing
    # with a symbol: whatever is found has the right derivative
    for u in (1 / (a + X + r), X / (a * X + r))
        w = S.integrate(u, X; timeout = 120)
        @test w === nothing || S._verify(w, S._s(u))
    end
end

@testset "OSRIntegrationBase's driver: the same rules, the same answers" begin
    B = S.OnBase.OSR
    R = S.load_rules()
    RB = S.OnBase.rules(R)
    @test length(RB.rules) == length(R.rules) && isempty(RB.skipped)
    @test S.OnBase.rules(R) === RB
    for u in ((a + b*x)^3, x * exp(-x), log(x)^2, 1 / (x^3 + 1), sin(x)^2, tan(x)^3, 1 / (a + b*sin(x)), exp(x) * sin(x),
              x^2 * asin(x), x * cosh(x), sqrt(x^2 + 1), x^m * (a + b*x), (1 + x) / sqrt(a + b*x),
              (d*x)^(5//2) * asinh(c*x),                      # a power SymJ splits: _frac_power_int
              1 / (1 + sqrt(1 - x^2)),                        # _root_denominator_int
              x * sqrt(cos(x)) + x / cos(x)^(3//2),           # integrals that cancel: partial.jl
              sqrt(1 - c*x) / (x * sqrt(c*x - 1)))            # proportional factors
        F = S.integrate(u, x; timeout = 120)
        G = S.integrate(u, x; timeout = 120, engine = :base)
        @test isantiderivative(G, u)
        @test F !== nothing && isequal(F, G) || isantiderivative(F, u)
    end
    r = S.integrate((a + b*x)^3, x; engine = :base, trace = true)
    @test r.status === :integrated && [s.id for s in r.steps] == [s.id for s in S.integrate((a + b*x)^3, x; trace = true).steps]
    @test S.integrate(exp(x) / log(x + sin(x)), x; engine = :base, timeout = 60) === nothing
    @test S.integrate(sin(x)^20 * exp(x)^3 * log(x + a), x; engine = :base, timeout = 0.0, trace = true).status === :timeout
    @test_throws ArgumentError S.integrate(x, x; engine = :other)
    # inside an integration by either, SymJOSR's steps that integrate a part use the same driver
    @test S._state().int === nothing
    p = S.test_problems(files = ["1.1.1.5-"], rules = R, timeout = 30, engine = :base).counts
    @test p[:wrong] == p[:error] == p[:timeout] == 0 && p[:verified] == 34
end
