# A precompile workload: compiled code for building rules and integrating, kept in the
# package image so the first load_rules() and integrate in a session don't compile it.
# Without it, the first load_rules() took ~12 s, 11.5 s of it compilation, mostly SymJ's
# own code recompiled (SymJ._derivative_rule 9 s, show(::Sym) 1.8 s) after JSON's loading
# invalidates SymJ's precompiled copies.
#
# The rules downloaded at run time may not exist when the package precompiles, so the
# workload builds a few rules kept in workload_rules.json: RUBI rules from
# OpenSymbolicRules/Integration (MIT License, Copyright (c) 2026 Sébastien Celles), 1.1.1.1
# whole and the first rules of 3.1.1 and 4.1.0.1.
using PrecompileTools: @setup_workload, @compile_workload

const _WORKLOAD_RULES = joinpath(@__DIR__, "workload_rules.json")
include_dependency(_WORKLOAD_RULES)

@setup_workload begin
    text = read(_WORKLOAD_RULES, String)
    @compile_workload begin
        es = JSON.parse(text)
        JSON.json(Any[e["rule"] for e in es])                 # (load_rules: HOST_MISSING)
        _apply_errata(Any[e["rule"] for e in es], es[1]["file"], "1.1.1.1", Any[])
        rules = OSRRule[]
        for e in es
            r = _mkrule(e["file"], e["rule"])
            r isa OSRRule && push!(rules, r)
        end
        R = RuleSet(rules, NamedTuple{(:file, :id, :reason),Tuple{String,Int,String}}[], Dict{String,Int}(),
                    nothing, NamedTuple{(:file, :id, :action, :issue),Tuple{String,Int,String,String}}[])
        x = Sym(:x)
        for f in (x^3, (1 + 2x)^5, 1 / (3 + x), log(2x), sin(x)^2)
            integrate(f, x; rules = R, timeout = 10.0)
            integrate(f, x; rules = R, timeout = 10.0, engine = :base)
        end
        empty!(OnBase._RULESETS)
        f = SymJ.SymFunction(:f)
        diff(f(x)^2 + sin(x) * f(x), x)
        string(sin(x)^2 / (1 + x) + f(x))
    end
end
# load_rules reads the downloaded rules, so it is compiled without being run
precompile(load_rules, ())
