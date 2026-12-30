# An OSR pattern in the form expressions have (kernel.jl): numbers computed, 1/2 as a Julia
# Rational; Sqrt[u] as u^(1/2); an integer power of a product or of a power taken inside,
# (u^(3/2) v)^-1 as u^(-3/2) v^-1; products and sums flat, without factors 1.
function normal_pattern(n)
    n isa AbstractFloat && return _int(rationalize(n))         # 0.5, exactly
    isapp(n) || return n
    h, as = head(n), Any[normal_pattern(a) for a in args(n)]
    h == "Sqrt" && return _normal_power(as[1], 1 // 2)
    h == "Rational" && all(a -> a isa Number, as) && return _int(as[1] // as[2])
    h == "Power" && return _normal_power(as[1], as[2])
    (h == "Multiply" || h == "Add") || return Any[h; as]
    op, c, rest = h == "Add" ? (+) : (*), h == "Add" ? 0 // 1 : 1 // 1, Any[]
    for a in as, b in (isapp(a) && head(a) == h ? args(a) : (a,))
        b isa Union{Integer,Rational} ? (c = op(c, b)) : push!(rest, b)
    end
    c == (h == "Add" ? 0 : 1) || pushfirst!(rest, _int(c))
    isempty(rest) ? _int(c) : length(rest) == 1 ? rest[1] : Any[h; rest]
end
_int(v) = v isa Rational && isinteger(v) ? Int(v) : v
function _normal_power(b, e)
    e == 1 && return b
    b isa Union{Integer,Rational} && e isa Integer && return _int((b // 1)^e)
    if e isa Integer && isapp(b)
        head(b) == "Multiply" && return normal_pattern(Any["Multiply"; Any[_normal_power(a, e) for a in args(b)]])
        if head(b) == "Power"
            b[3] isa Number && return _normal_power(b[2], _int(b[3] * e))
            throw(OSRError("pattern: a power of a power"))
        end
    end
    Any["Power", b, e]
end
