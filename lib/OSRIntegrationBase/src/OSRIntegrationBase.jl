"""
    OSRIntegrationBase

Rule-based integration with the OpenSymbolicRules (RUBI) rules, for any symbolic package.
What it needs of one is a `Kernel`: see `kernel.jl` for the interface. The packages that
use it (SymJOSR, SymbolicUtilsOSR) supply a kernel and its pattern matcher.
"""
module OSRIntegrationBase

import JSON

include("kernel.jl")
include("numeric.jl")
include("osr.jl")
include("algebra.jl")
include("functions.jl")
include("functions2.jl")
include("patterns.jl")
include("driver.jl")
include("partial.jl")

end
