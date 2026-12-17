# ---- InertTrigQ, TrigSimplify, TrigSimplifyQ (IntegrationUtilityFunctions.m)
#
# RUBI's integrand trig functions are its inert sin, ..., csc; here they are SymJ's own (see
# heads.jl), so InertTrigQ[F] holds for a trig function's head. It is not true of an
# application, sin(x), as in RUBI (MemberQ[{sin, ...}, sin[x]] is False).

_inert_head(f) = !(f isa Sym) && _fname(f) in _TRIG
_inert_reciprocal(f, g) = (_fname(f), _fname(g)) in ((:sin, :csc), (:cos, :sec), (:tan, :cot))
_inert_trig2(f, g) = _fname(f) === _fname(g) ? _inert_head(f) :
    _inert_head(f) && _inert_head(g) && (_inert_reciprocal(f, g) || _inert_reciprocal(g, f))
FUNCS["InertTrigQ"] = (fs...) -> length(fs) == 1 ? _inert_head(fs[1]) :
    length(fs) == 2 ? _inert_trig2(fs...) : _inert_trig2(fs[1], fs[2]) && _inert_trig2(fs[2], fs[3])

# TrigSimplify[u]: a bottom-up rewriting of u by TrigSimplifyAux's rules, each a pattern
# and a function of its bindings giving the result, or nothing when its condition fails.
# Left out: the first, a v^m + b v^n with InertTrigQ[v], which never applies (v is an
# expression there, sin[z], not a head), and the last, tan[v]^n tan[2v]^n. The rules
# RUBI has commented out are left out too.

_tsf(f, v = "v_") = Any[f, v]
_tsp(b, e) = Any["Power", b, e]
_tsm(xs...) = Any["Multiply", xs...]
_tsa(xs...) = Any["Add", xs...]
_tsint(xs...) = all(_isinteger, xs)
_tsposint(n) = _isinteger(n) && _rat(n) > 0
_tseq(a, b) = isequal(_s(a), _s(b))

function _trig_simplify_rules()
    rs = Tuple{Any,Function}[]
    rule(p, f) = push!(rs, (p, f))
    # Sin[z]^2 + Cos[z]^2 == 1, Sec[z]^2 - Tan[z]^2 == 1, Csc[z]^2 - Cot[z]^2 == 1
    for (f, g, s) in (("cos", "sin", 1), ("sec", "tan", -1), ("csc", "cot", -1))
        rule(_tsa(_tsm("a.", _tsp(_tsf(f, "u_"), 2)), _tsm("b.", _tsp(_tsf(g, "u_"), 2)), "v."),
            m -> _tseq(m[:a], s * m[:b]) ? m[:a] + m[:v] : nothing)
    end
    # a Cos[z]^2 == a - a Sin[z]^2
    rule(_tsp(_tsa(_tsm("a.", _tsp(_tsf("cos", "u_"), 2)), _tsm("b.", _tsp(_tsf("sin", "u_"), 2)), "v."), "n_"),
        m -> ((m[:b] - m[:a]) * sin(m[:u])^2 + m[:a] + m[:v])^m[:n])
    # 1 - Sin[z]^2 == Cos[z]^2, 1 - Cos[z]^2 == Sin[z]^2, 1 + Tan[z]^2 == Sec[z]^2,
    # 1 + Cot[z]^2 == Csc[z]^2, -1 + Sec[z]^2 == Tan[z]^2, -1 + Csc[z]^2 == Cot[z]^2
    for (f, s, g, keep) in (("sin", -1, cos, :u), ("cos", -1, sin, :u), ("tan", 1, sec, :u),
                             ("cot", 1, csc, :u), ("sec", -1, tan, :v), ("csc", -1, cot, :v))
        rule(_tsa("u_", _tsm("v.", _tsp(_tsf(f, "z_"), 2)), "w."),
            m -> _tseq(m[:u], s * m[:v]) ? m[keep] * g(m[:z])^2 + m[:w] : nothing)
    end
    # If a^2 - b^2 == 0, Sin[z]^2/(a + b Cos[z]) == 1/a - Cos[z]/b, and with sin, cos swapped
    for (f, g, G) in (("sin", "cos", cos), ("cos", "sin", sin))
        rule(_tsm("u.", _tsp(_tsf(f), 2), _tsp(_tsa("a_", _tsm("b.", _tsf(g))), -1)),
            m -> FUNCS["EqQ"](m[:a]^2 - m[:b]^2, 0) ? m[:u] * (1 / m[:a] - G(m[:v]) / m[:b]) : nothing)
    end
    # If n is an integer, Tan[z]^n/(a + b Tan[z]^n) == 1/(b + a Cot[z]^n), and likewise
    for (f, G) in (("tan", cot), ("cot", tan), ("sec", cos), ("csc", sin))
        rule(_tsm("u.", _tsp(_tsf(f), "n."), _tsp(_tsa("a_", _tsm("b.", _tsp(_tsf(f), "n."))), -1)),
            m -> _tsposint(m[:n]) && m[:a].kind != SymJ.ADD ? m[:u] / (m[:b] + m[:a] * G(m[:v])^m[:n]) : nothing)
    end
    # If n is an integer, Tan[z]^n/(a + b Sec[z]^n) == Sin[z]^n/(b + a Cos[z]^n), and for cot, csc
    for (f, g, F, G) in (("tan", "sec", sin, cos), ("cot", "csc", cos, sin))
        rule(_tsm("u.", _tsp(_tsf(f), "n."), _tsp(_tsa("a_", _tsm("b.", _tsp(_tsf(g), "n."))), -1)),
            m -> _tsposint(m[:n]) && m[:a].kind != SymJ.ADD ?
                m[:u] * F(m[:v])^m[:n] / (m[:b] + m[:a] * G(m[:v])^m[:n]) : nothing)
    end
    # a Sec[z] + b Tan[z] == Sec[z] (a + b Sin[z]), a Csc[z] + b Cot[z] == Csc[z] (a + b Cos[z]),
    # a Tan[z] + b Sin[z] == Tan[z] (a + b Cos[z]), a Cot[z] + b Cos[z] == Cot[z] (a + b Sin[z])
    for (f, g, F, G) in (("sec", "tan", sec, sin), ("csc", "cot", csc, cos), ("tan", "sin", tan, cos), ("cot", "cos", cot, sin))
        rule(_tsm("u.", _tsp(_tsa(_tsm("a.", _tsp(_tsf(f), "n.")), _tsm("b.", _tsp(_tsf(g), "n."))), "p.")),
            m -> _tsint(m[:n], m[:p]) ?
                m[:u] * F(m[:v])^(m[:n] * m[:p]) * (m[:a] + m[:b] * G(m[:v])^m[:n])^m[:p] : nothing)
    end
    # a + b Tan[z] + c Sec[z] == Sec[z] (c + b Sin[z] + a Cos[z]), times a power of cos or sec;
    # a + b Cot[z] + c Csc[z] == Csc[z] (c + b Cos[z] + a Sin[z]), times a power of sin or csc
    for (t, s, S, C, outer, sgn) in (("tan", "sec", sin, cos, "cos", -1), ("tan", "sec", sin, cos, "sec", 1),
                                     ("cot", "csc", cos, sin, "sin", -1), ("cot", "csc", cos, sin, "csc", 1))
        O = outer == "cos" ? cos : outer == "sec" ? sec : outer == "sin" ? sin : csc
        rule(_tsm("u.", _tsp(_tsf(outer), "m."),
                _tsp(_tsa("a.", _tsm("b.", _tsp(_tsf(t), "n.")), _tsm("c.", _tsp(_tsf(s), "n."))), "p.")),
            m -> _tsint(m[:m], m[:n], m[:p]) ?
                m[:u] * O(m[:v])^(m[:m] + sgn * m[:n] * m[:p]) *
                    (m[:c] + m[:b] * S(m[:v])^m[:n] + m[:a] * C(m[:v])^m[:n])^m[:p] : nothing)
    end
    # If n is an integer, a Csc[z]^m + b Sin[z]^n == (a + b Sin[z]^(m + n))/Sin[z]^m, and for
    # sec, cos
    for (f, g, G, H) in (("csc", "sin", sin, cos), ("sec", "cos", cos, sin))
        rule(_tsm("u.", _tsp(_tsa(_tsm("a.", _tsp(_tsf(f), "m.")), _tsm("b.", _tsp(_tsf(g), "n."))), "p.")),
            function (m)
                a, b, mm, n, p, v = m[:a], m[:b], m[:m], m[:n], m[:p], m[:v]
                _tsint(mm, n) || return nothing
                FUNCS["EqQ"](mm + n - 2, 0) && FUNCS["EqQ"](a + b, 0) ?
                    m[:u] * (a * H(v)^2 / G(v)^mm)^p : m[:u] * ((a + b * G(v)^(mm + n)) / G(v)^mm)^p
            end)
    end
    [SymJ.rule(SymJ.pattern(pat(p)) => _ts_try(f)) for (p, f) in rs]
end
const _TSR = Ref{Any}(nothing)
_ts_rules() = _TSR[] === nothing ? (_TSR[] = _trig_simplify_rules()) : _TSR[]

_has_trig(u) = u isa Sym && ((u.kind == SymJ.FN && u.name in _TRIG) || any(_has_trig, u.args) || any(_has_trig, u.exps))

# The coefficients a, b, c of the rules for sums of trig functions of v are free of trig
# functions of v. Mathematica has cos(x)^3 sec(x)^2 as Cos[x], so RUBI's a, b never have
# them; SymJ keeps both, and cos(x)^3 sec(x)^2 x e^sin(x) - sec(x)^2 sin(x) e^sin(x)
# (4.7.7 #798) matched a sec(x)^m + b cos(x)^n with a, b the rest of each term: the result
# was no simpler, so TrigSimplifyQ held for every form the rules gave it (0.5 s -> 46 s).
_has_trig_of(e::Sym, v) = (e.kind == SymJ.FN && e.name in _TRIG && isequal(e.args[1], v)) ||
    any(a -> _has_trig_of(a, v), e.args) || any(a -> _has_trig_of(a, v), e.exps)
_has_trig_of(e, v) = false
# One match m of a rule with right side f: its value, or nothing, and the next match is
# tried. The matches are not listed first (eachmatch): sin(z)^2 v + u + w has 32,764 for a
# sum of 14 terms, and SymJ compares each with all before it, 40 s with no deadline check
# (4.2.3.1 #455).
_ts_try(f) = function (m)
    _check_deadline()
    b = Dict{Symbol,Sym}(k => _s(v) for (k, v) in m)
    haskey(b, :v) && any(k -> haskey(b, k) && _has_trig_of(b[k], b[:v]), (:a, :b, :c)) && return nothing
    w = try f(b) catch err; err isa KeyError ? nothing : rethrow() end
    w === nothing ? nothing : _s(w)
end
function _trig_simplify_aux(u::Sym)
    for r in _ts_rules()
        w = r(u)
        w === nothing || return w
    end
    u
end
function _trig_simplify(u)
    (u isa Sym && _has_trig(u)) || return u
    isempty(u.args) || (u = SymJ._rw_parts(_trig_simplify, u))
    _trig_simplify_aux(u)
end
FUNCS["TrigSimplify"] = u -> _trig_simplify(_s(u))
FUNCS["TrigSimplifyQ"] = u -> (v = _s(u); !isequal(_trig_simplify(v), v))

# CalculusFreeQ[u, x]: u has no integral left (4.7.5 #72 keeps its tan(v/2) substitution
# only when the integral it gives is done)
FUNCS["CalculusFreeQ"] = (u, x = nothing) -> !(u isa Sym && _has_int(u))

# 4.7.5 #72, RUBI's last rule for a function of trig functions, substitutes x -> tan(v/2)
# and integrates the result to see whether that works. It is only tried here for a
# rational function of the trig functions: with a fractional power, sqrt(e sin(x)) sin(x)^5/
# (a + b cos(x)) (4.2.1.2 #58), the substitution gives an algebraic integrand whose
# integration took the whole time limit, where the 9.3 rules that come after integrate it
# in 0.3 s. (With only the time allowed by Block below, seven such problems still timed
# out, each trying the rule for several of its sub-integrals.)
_trig_rational(u, x) = !(u isa Sym) || !has(u, x) ||
    (u.kind == SymJ.POW ? _isinteger(u.args[2]) && _trig_rational(u.args[1], x) :
     u.kind == SymJ.MUL ? all(e -> _isinteger(e), (e for (a, e) in zip(u.args, u.exps) if has(a, x))) &&
        all(a -> _trig_rational(a, x), u.args) :
     u.kind == SymJ.FN ? u.name in _TRIG :
     all(a -> _trig_rational(a, x), u.args))
FUNCS["RationalFunctionOfTrigQ"] = (u, x) -> _trig_rational(_s(u), _s(x))
# extra guards for rules as OSR has them, (file, id) => constraints, put first
const HOST_GUARDS = Dict{Tuple{String,Int},Vector{Any}}(
    ("4-trig/4.7-miscellaneous/4.7.5-Inert-trig-functions.json", 72) => Any[Any["RationalFunctionOfTrigQ", "u", "x"]],
    # 3.5 #44, Int[u] by x -> log(a x^n) when u x is a function of it: tried for every
    # integrand that comes to it, and its FunctionOfLog[Cancel[x u], x] cancels first
    ("3-logarithms/3.5-Miscellaneous-logarithms.json", 44) => Any[Any["HasLogQ", "u", "x"]],
)

# Block[{$ShowSteps = False, …}, body]: the body (its bindings only turn off step display).
# RUBI uses it in 4.7.5 #72 alone, to try the integral the substitution gives. Here the
# trials of one integration have BLOCK_TIME seconds between them, and a trial that runs
# past what is left fails (the rules after #72 are tried), as do the trials after it.
# 1/(i tan(x)^3 + 1), from 1/(coth(x)^3 + 1) (6.4.7 #50), gives a rational function with
# complex coefficients that took the whole time limit; the hyperbolic rules after #72
# take 0.3 s. (A limit for each trial was not enough: 6.3.1 #44 tried #72 for 21 of its
# sub-integrals, 21 s.) Integrands that were cut off are not remembered as failures.
const BLOCK_TIME = Ref(5.0)
SPECIAL["Block"] = function (as, c::Ctx)
    length(as) == 2 || throw(OSRError("Block: arity"))
    st = _state()
    st.rules === nothing && return ev(as[2], c)
    st.block_left > 0 || throw(GiveUp(nothing))
    old, failed, t0 = st.deadline, copy(st.failed), time()
    st.deadline = min(old, t0 + st.block_left)
    try
        SymJ.with_time_limit(() -> ev(as[2], c), st.block_left)
    catch err
        (_timedout(err) && time() < old) || rethrow()
        st.failed = failed
        throw(GiveUp(nothing))
    finally
        st.deadline = old
        st.block_left -= time() - t0
    end
end
