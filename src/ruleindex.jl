# An index of the rules by the function heads their patterns need, so that _int tries only
# the rules that can match. A typical integrand is matched against ~6,500 of the 7,300
# rules' patterns (SymJ's _quickfail passes ~90% of them), of which ~120 match: about half
# of integration time went to the failed matches. (This is the idea of e-matching's
# indexes, egg's and Metatheory's, without the e-graph.)
#
# A rule's mask has a bit for each function (sin, log, asech, …) its pattern can match only
# if the integrand has it, read from SymJ's compiled pattern (_PNode): a function node
# needs its name and what its arguments need, a power what its base and exponent need, a
# product what all its parts need, and a sum what its parts need, except the terms that
# can be absent (~!b * t, with b = 0: the condition of SymJ's _quickfail). Literals are
# compared structurally (SymJ's _eq), so a literal part needs every function in it. A
# slot, or a function slot (~f)(…), needs nothing itself. The rules are tried in their
# order, as before: the index only skips rules whose patterns can't match.

struct RuleIndex
    bits::Dict{Symbol,Int}        # function name => bit
    masks::Vector{UInt128}        # rule i's needed functions
    inert::BitVector              # rule i's pattern has RUBI's inert trig functions (sin, ...)
    algebraic::BitVector          # rule i fails on an integrand with exp, sin, … of x: _algebraic_rule
    maxfactors::Vector{Int}       # the most factors a product rule i matches can have
end

# RUBI's inert trig functions (lower case) are those of an integrand it has deactivated
# (4.1.0.1: Int[u] := Int[DeactivateTrig[u, x]] /; FunctionOfTrigOfLinearQ[u, x]); here they
# are the ordinary ones, so a rule with them in its pattern is tried only on such an
# integrand. Otherwise 4.1.0.2 #16, Int[(a sec)^m (b tan)^n] with b not in its FreeQ,
# takes x^2 sec(x) tan(x) with b = x^2 and gives sec(x) (5.5.2 #30: Int[asec(a + b x)^2]).
const _INERT_TRIG = ("sin", "cos", "tan", "cot", "sec", "csc")
_has_inert(p) = p isa AbstractVector && !isempty(p) &&
    ((p[1] isa AbstractString && p[1] in _INERT_TRIG) || any(_has_inert, @view p[2:end]))
_inert_pattern(r) = (p = r.pattern; p isa AbstractVector && length(p) >= 2 && _has_inert(p[2]))

const _PNodeT = SymJ._PNode
_pnode_heads!(out::Set{Symbol}, s::Sym) = (s.kind == SymJ.FN && push!(out, s.name);
    foreach(a -> _pnode_heads!(out, a), s.args); foreach(a -> _pnode_heads!(out, a), s.exps); out)

# the function names a pattern node can match only in a subject that has them
function _needed_heads!(out::Set{Symbol}, p::_PNodeT)
    K = p.kind
    if K == SymJ._P_LIT
        _pnode_heads!(out, p.sym)
    elseif K == SymJ._P_FN
        push!(out, p.name)
        foreach(q -> _needed_heads!(out, q), p.kids)
    elseif K == SymJ._P_HEAD || K == SymJ._P_POW
        foreach(q -> _needed_heads!(out, q), p.kids)
    elseif K == SymJ._P_MUL
        foreach(l -> _pnode_heads!(out, l), p.literals)
        foreach(q -> _needed_heads!(out, q), p.kids)
    elseif K == SymJ._P_ADD
        foreach(l -> _pnode_heads!(out, l), p.literals)
        for q in p.kids
            _optional_term(q) || _needed_heads!(out, q)
        end
    end
    out
end
# a sum's term ~!b*t, absent when b = 0 (as in SymJ's _quickfail)
_optional_term(q::_PNodeT) = q.kind == SymJ._P_MUL && length(SymJ._slotnames!(Set{Symbol}(), q.sym)) == 1 &&
    any(sl -> sl.flavor == SymJ._SL_DEF, q.slots)

function RuleIndex(rules::AbstractVector)
    hs = [_needed_heads!(Set{Symbol}(), r.rule.lhs.node) for r in rules]
    names = sort!(collect(union(Set{Symbol}(), hs...)))
    # more distinct functions than bits: the rarest ones are left out of the masks (a rule
    # needing only those is then always tried)
    if length(names) > 128
        freq = Dict(n => count(h -> n in h, hs) for n in names)
        names = sort!(first(sort(names; by = n -> -freq[n]), 128))
    end
    bits = Dict(n => i - 1 for (i, n) in enumerate(names))
    masks = [reduce(|, (UInt128(1) << bits[n] for n in h if haskey(bits, n)); init = UInt128(0)) for h in hs]
    RuleIndex(bits, masks, BitVector(_inert_pattern(r) for r in rules), BitVector(_algebraic_rule(r) for r in rules),
        Int[_max_factors(r) for r in rules])
end

# the bits of the functions in u
function _head_mask(u::Sym, bits::Dict{Symbol,Int})
    m = UInt128(0)
    if u.kind == SymJ.FN
        b = get(bits, u.name, -1)
        b >= 0 && (m |= UInt128(1) << b)
    end
    for a in u.args; m |= _head_mask(a, bits); end
    for a in u.exps; m |= _head_mask(a, bits); end
    m
end
_may_match(ix::RuleIndex, i::Int, m::UInt128) = ix.masks[i] & ~m == 0

# Algebraic rules: Int[p] with p built from x, numbers and slots by +, ×, powers and Sqrt,
# each slot FreeQ of x or an integer (FreeQ, IntegerQ, IGtQ, …) or, outside an exponent,
# a polynomial in x (PolyQ, LinearQ, …), by the rule's constraints (those not under Or or
# Not). Whatever such a p matches is algebraic in x, so it can't be an integrand with a
# power with x in its exponent or a function of x (exp, sin, log, …) in it: the rule is
# skipped for one. The matcher would find out only after trying every way to give the
# integrand's factors to the pattern's parts, evaluating the guards each time: ~k^3 ways
# for 1.1.1.6 #5's Px (a + b x)^m (c + d x)^n (e + f x)^p on k linear factors (6 s for
# (x-1)(x-2)^2…(x-13)^13 e^-x).
const _FREE_PREDS = ("FreeQ",)
const _NUMBER_PREDS = ("IntegerQ", "IntegersQ", "RationalQ", "FractionQ", "IGtQ", "ILtQ", "IGeQ", "ILeQ")
const _POLY_PREDS = ("PolyQ", "PolynomialQ", "LinearQ", "QuadraticQ")
function _algebraic_rule(r)
    p = r.pattern
    (p isa AbstractVector && length(p) == 3 && p[1] == "Int") || return false
    free, poly = Set{String}(), Set{String}()
    cs = r.constraints isa AbstractVector ? Any[r.constraints...] : Any[]
    while !isempty(cs)
        c = popfirst!(cs)
        (c isa AbstractVector && !isempty(c)) || continue
        h = c[1]
        args(a) = a isa AbstractVector && !isempty(a) && a[1] == "List" ? @view(a[2:end]) : (a,)
        if h == "And"
            append!(cs, @view c[2:end])
        elseif h in _FREE_PREDS && length(c) == 3 && c[3] == "x"
            foreach(n -> n isa AbstractString && push!(free, n), args(c[2]))
        elseif h in ("IntegerQ", "IntegersQ", "RationalQ", "FractionQ")
            foreach(n -> n isa AbstractString && push!(free, n), @view c[2:end])
        elseif h in _NUMBER_PREDS && length(c) >= 2
            c[2] isa AbstractString && push!(free, c[2])
        elseif h in _POLY_PREDS && length(c) >= 3 && c[3] == "x"
            foreach(n -> n isa AbstractString && push!(poly, n), args(c[2]))
        end
    end
    _algebraic_pattern(p[2], false, free, poly)
end
function _algebraic_pattern(p, inexp::Bool, free, poly)
    p isa Number && return true
    if p isa AbstractString
        p in ("x_", "x") && return !inexp
        n = endswith(p, ".") ? p[1:end-1] : p     # a. (optional), a_, a_., a_Integer
        i = findfirst('_', n)
        t = i === nothing ? "" : n[i+1:end]
        t in ("Integer", "Rational") && return true
        t == "" || return false
        n = i === nothing ? n : n[1:i-1]
        return n in free || (!inexp && n in poly)
    end
    (p isa AbstractVector && !isempty(p)) || return false
    h = p[1]
    h in ("Add", "Multiply") && return all(q -> _algebraic_pattern(q, inexp, free, poly), @view p[2:end])
    h == "Sqrt" && length(p) == 2 && return _algebraic_pattern(p[2], inexp, free, poly)
    h == "Power" && length(p) == 3 &&
        return _algebraic_pattern(p[2], inexp, free, poly) && _algebraic_pattern(p[3], true, free, poly)
    false
end
# u has a power with x in its exponent or a function of x
_transcendental(u::Sym) =
    (u.kind == SymJ.FN && has(u, X)) || (u.kind == SymJ.POW && has(u.args[2], X)) ||
    any(e -> has(e, X), u.exps) || any(_transcendental, u.args)

# Int[k1 k2 … kn] with each k a sum, a function, or a power of one with a slot or number
# for exponent: each k matches one factor of the integrand, so the pattern matches a
# product of at most n factors (its numeric coefficient aside). (Not a plain slot, which
# takes a product of factors, nor a power of a product, (d sec(x))^m, which is d^m
# sec(x)^m.) Before SymJ #318 the matcher found that out only after giving the
# integrand's factors to the k's every way it can (~11^4 ways for 1.1.1.4 #42's four
# linear factors on a product of 11). SymJ's _quickfail now rejects too many factors or
# terms at every level of a pattern; this check is kept because it skips the rule
# without calling its matcher (trig problems ~15% slower without it).
function _max_factors(r)
    p = r.pattern
    (p isa AbstractVector && length(p) == 3 && p[1] == "Int" && p[2] isa AbstractVector &&
        !isempty(p[2]) && p[2][1] == "Multiply") || return typemax(Int)
    kids = @view p[2][2:end]
    all(_one_factor, kids) || return typemax(Int)
    length(kids)
end
_one_factor(k) = _one_factor_base(k) ||
    (k isa AbstractVector && length(k) == 3 && k[1] == "Power" && _one_factor_base(k[2]) && (k[3] isa AbstractString || k[3] isa Number)) ||
    (k isa AbstractVector && length(k) == 2 && k[1] == "Sqrt" && _one_factor_base(k[2]))
_one_factor_base(k) = k isa AbstractVector && !isempty(k) && k[1] isa AbstractString && !(k[1] in ("Multiply", "Power", "Sqrt"))
_nfactors(u::Sym) = u.kind == SymJ.MUL ? length(u.args) : 1

# for testing the index: when set, _int also matches the rules the index skips, and counts
# (in INDEX_MISSES) those whose pattern matched after all
const INDEX_CHECK = Ref(false)
const INDEX_MISSES = Threads.Atomic{Int}(0)
function _pattern_matches(r, u::Sym)
    SymJ._quickfail(r.rule.lhs.node, u) && return false
    found = Ref(false)
    SymJ._pm(r.rule.lhs.node, u, SymJ._Binds(), SymJ._gdone(B -> (found[] = true; true)))
    found[]
end
