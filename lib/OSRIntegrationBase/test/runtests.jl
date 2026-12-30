# The shared code needs a kernel: its tests are those of SymbolicUtilsOSR and SymJOSR.
using Test, OSRIntegrationBase
@test OSRIntegrationBase.wildcard("b.") == (:b, :optional, nothing)
@test OSRIntegrationBase.wildcard("m_integer") == (:m, :blank, "integer")
