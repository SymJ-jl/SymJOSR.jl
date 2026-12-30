"""
    SymJOSR

The OpenSymbolicRules (OSR) rule sets in SymJ. The first, and so far only, is RUBI's
rule-based integration, from <https://github.com/OpenSymbolicRules/Integration>: its
rules become SymJ pattern-matching rules, with RUBI's predicates as their guards.

```julia
using SymJ, SymJOSR
@syms x a b
SymJOSR.integrate((a + b*x)^3, x)
```

The rule data is downloaded on first use; see [`SymJOSR.rules_dir`](@ref).
"""
module SymJOSR

# SymJ before JSON: in the other order, precompiling this package on Julia 1.12 does
# not finish (the docstrings' processing is re-inferred, for over an hour on CI)
using SymJ
using SymJ: Sym, subs
import CodecZlib, Downloads, JSON, Random, Scratch, Tar

include("access.jl")
include("fetch.jl")
include("errata.jl")
include("osr.jl")
include("heads.jl")
include("predicates.jl")
include("derivatives.jl")
include("utilities.jl")
include("sums.jl")
include("structure.jl")
include("trigsimplify.jl")
include("powervariable.jl")
include("fractional.jl")
include("trigsubst.jl")
include("linear.jl")
include("trigforms.jl")
include("normalize.jl")
include("simpler.jl")
include("euler.jl")
include("trigreduce.jl")
include("specialfunctions.jl")
include("ruleindex.jl")
include("integration.jl")
include("onbase.jl")
include("testsuite.jl")
include("precompile.jl")

# SymJ.integrate without SymJIntegrate: SymJOSR's antiderivatives; definite integrals,
# integration over ℝ (log|u|, pieces) and the rest are SymJ's. (SymJIntegrate registers
# its own, with a higher priority; SymJ's RischIntegrate extension, a lower one. An older
# SymJ has no integrators.)
function _register_integrator()
    isdefined(SymJ, :register_integrator!) || return
    SymJ.register_integrator!(SymJ.Integrator(; name = :symjosr, priority = 2, antiderivative = _symj_antiderivative))
end
function _symj_antiderivative(f::Sym, x::Sym; timeout::Real = 30.0, kw...)
    F = integrate(f, x; timeout)
    F === nothing && throw(ArgumentError("integrate: no antiderivative found for $f in $x"))
    F
end

function __init__()
    _register_functions()
    _register_integrator()
end

end
