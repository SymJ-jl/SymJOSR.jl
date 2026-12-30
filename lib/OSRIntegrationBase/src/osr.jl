# OSR expressions, as parsed from JSON, and their meaning. An integer, a string (a name) or
# an array, an application [head, args...] when its first element is a string and a list
# otherwise. As in SymJOSR's osr.jl, with the kernel K as the first argument of every head:
#
#   FUNCS[head]   = f(K, args...)               arguments evaluated first
#   SPECIAL[head] = f(args::AbstractVector, c)  arguments unevaluated

const FUNCS = Dict{String,Function}()
const SPECIAL = Dict{String,Function}()

"`@osrfunc Name(K, args...) = body` registers the meaning of the OSR head `Name`."
macro osrfunc(ex)
    sig, body = ex.args
    esc(:($FUNCS[$(string(sig.args[1]))] = ($(sig.args[2:end]...),) -> $body))
end

struct OSRError <: Exception
    msg::String
end
Base.showerror(io::IO, e::OSRError) = print(io, "OSRError: ", e.msg)

isapp(n) = n isa AbstractVector && !isempty(n) && first(n) isa AbstractString
head(n) = first(n)::AbstractString
args(n) = @view n[2:end]

"the wildcard a string names in a pattern, (name, :blank or :optional, type), or nothing"
function wildcard(s::AbstractString)
    endswith(s, ".") && occursin(r"^[A-Za-z]\w*\.$", s) && return (Symbol(chop(s)), :optional, nothing)
    m = match(r"^([A-Za-z][A-Za-z0-9]*)_([a-z]*)$", s)
    m === nothing ? nothing : (Symbol(m[1]), :blank, isempty(m[2]) ? nothing : String(m[2]))
end

# What the kernel K gives a head or a name: what is registered above, or its own. A package with
# its own versions (SymJOSR has all of RUBI's utilities) overrides these.
head_function(K::Kernel, h) = get(FUNCS, h, nothing)         # f(K, args...), or nothing
special_head(K::Kernel, h) = get(SPECIAL, h, nothing)        # f(args, c), or nothing
atom(K::Kernel, n) = nothing                                 # a name's value (EulerGamma, ...), or nothing
# f[args...] for a slot f_ in place of a function: f is what the matcher bound, or FuncName
apply_head(K::Kernel, f::Symbol, vs) = fncall(K, f, vs)
"a function's name as a value, as in MemberQ[{Sin, Cos}, F]"
struct FuncName
    name::String
end
apply_head(K::Kernel, f::FuncName, vs) = head_function(K, f.name)(K, vs...)

const CONSTANTS = Dict("Pi" => :Pi, "E" => :E, "ImaginaryI" => :I, "I" => :I)

# the kernel, the slots' values, the state of the integration and the depth in it; free:
# unbound names are variables (reading a problem)
struct Ctx{T<:Kernel,S}
    K::T
    env::Dict{Symbol,Any}
    state::S
    depth::Int
    free::Bool
end

ev(n::Bool, c::Ctx) = n
ev(n::Number, c::Ctx) = number(c.K, n)
function ev(n::AbstractString, c::Ctx)
    n == "x" && return intvar(c.K)
    v = get(c.env, Symbol(n), nothing)
    v === nothing || return v
    n == "True" && return true
    n == "False" && return false
    haskey(CONSTANTS, n) && return constant(c.K, CONSTANTS[n])
    v = atom(c.K, n)
    v === nothing || return v
    c.free && return symbol(c.K, Symbol(n))
    head_function(c.K, n) === nothing ? throw(OSRError("unbound name $n")) : FuncName(n)
end
function ev(n::AbstractVector, c::Ctx)
    isapp(n) || return Any[ev(a, c) for a in n]
    h = head(n)
    s = special_head(c.K, h)
    s === nothing || return s(args(n), c)
    vs = Any[ev(a, c) for a in args(n)]
    f = head_function(c.K, h)
    f === nothing || return f(c.K, vs...)
    f = get(c.env, Symbol(h), nothing)               # a head slot's function, F[u]
    f === nothing || return apply_head(c.K, f, vs)
    c.free && return fncall(c.K, Symbol(h), vs)      # (a problem's f[x])
    throw(OSRError("unsupported head $h"))
end

"an OSR expression without slots, its names as variables, as an expression of the kernel"
read_osr(K::Kernel, n) = ev(n, Ctx(K, Dict{Symbol,Any}(), nothing, 0, true))

# all guards hold; an error in one is false, as in SymJOSR
function guards_hold(gs, c::Ctx)
    for g in gs
        ok = try
            ev(g, c) === true
        catch err
            (err isa InterruptException || timed_out(c.K, err)) && rethrow()
            false
        end
        ok || return false
    end
    true
end

# the names FreeQ[_, x] guards, which a matcher may test early
function free_names(guards)
    out = Set{Symbol}()
    for g in guards
        (isapp(g) && head(g) == "FreeQ" && length(g) == 3 && g[3] == "x") || continue
        l = g[2]
        for a in (isapp(l) && head(l) == "List" ? args(l) : l isa AbstractVector ? l : Any[l])
            a isa AbstractString && push!(out, Symbol(a))
        end
    end
    out
end

function slot_names!(out, n)
    if n isa AbstractString
        w = wildcard(n)
        w === nothing || push!(out, String(w[1]))
    elseif n isa AbstractVector
        foreach(a -> slot_names!(out, a), n)
    end
    out
end
# names in a pattern that are neither slots nor constants: values bound outside it
_outer_names(K, n) = n isa AbstractString ?
    (wildcard(n) === nothing && n != "x" && !haskey(CONSTANTS, n) && atom(K, n) === nothing ? [n] : String[]) :
    isapp(n) ? unique(reduce(vcat, map(a -> _outer_names(K, a), args(n)); init = String[])) : String[]
_with_values(n, vals) = n isa AbstractString ? get(vals, n, n) :
    isapp(n) ? Any[head(n); Any[_with_values(a, vals) for a in args(n)]] : n
# the heads and names in n that have no meaning for K
function unknown!(out, K, n, slots)
    if n isa AbstractString
        n in ("x", "True", "False") || n in slots || haskey(CONSTANTS, n) || atom(K, n) !== nothing ||
            head_function(K, n) !== nothing || push!(out, n)
    elseif isapp(n)
        h = head(n)
        special_head(K, h) !== nothing || head_function(K, h) !== nothing || h in slots || push!(out, h)
        if h == "MatchQ" && length(n) == 3
            p, test = _matchq_parts(n[3])
            unknown!(out, K, n[2], slots)
            outer = _outer_names(K, p)               # bound by the rule
            foreach(m -> unknown!(out, K, m, slots), outer)
            why = try
                compile_pattern(K, pattern_form(K, _with_values(p, Dict{String,Any}(m => symbol(K, Symbol(m)) for m in outer))), Set{Symbol}())
                nothing
            catch err
                err isa InterruptException && rethrow()
                "MatchQ pattern: " * first(sprint(showerror, err), 60)
            end
            why === nothing || push!(out, why)
            test === nothing || unknown!(out, K, test, union(slots, slot_names!(Set{String}(), p)))
        elseif h in ("With", "Module") && length(n) == 3 && isapp(n[2])      # the locals are bound in the body
            bs = args(n[2])
            for b in bs
                isapp(b) && head(b) == "Set" ? unknown!(out, K, b[3], slots) :
                    h == "Module" && b isa AbstractString || push!(out, h * " with a local without a value")
            end
            unknown!(out, K, n[3], union(slots, [String(b isa AbstractString ? b : b[2]) for b in bs]))
        elseif h == "Block" && length(n) == 3         # (its bindings only turn off step display)
            unknown!(out, K, n[3], slots)
        elseif h == "Sum" && length(n) == 3 && isapp(n[3]) && length(n[3]) == 4 && n[3][2] isa AbstractString
            foreach(a -> unknown!(out, K, a, slots), n[3][3:4])              # Sum[u, {k, lo, hi}]: k is bound in u
            unknown!(out, K, n[2], union(slots, [n[3][2]]))
        else
            foreach(a -> unknown!(out, K, a, slots), args(n))
        end
    elseif n isa AbstractVector
        foreach(a -> unknown!(out, K, a, slots), n)
    end
    out
end
