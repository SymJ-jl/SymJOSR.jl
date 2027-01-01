# SymJOSR

Rule sets from [OpenSymbolicRules](https://github.com/OpenSymbolicRules) (OSR) for
[SymJ](https://github.com/SymJ-jl/SymJ.jl). The first is RUBI, Albert Rich's
rule-based integrator, from the
[OSR Integration](https://github.com/OpenSymbolicRules/Integration) JSON files.

```julia
using SymJ, SymJOSR
@syms x a b
SymJOSR.integrate(x * (a + b*x)^5, x)
SymJOSR.integrate((a + b*x)^3, x; trace = true)    # the result, and the rules applied
```

Not registered yet: `SymJ` is taken from GitHub through `[sources]` (Julia 1.12+).

## How it works

* **Rules are data, from OSRIntegrationBase.** By default they are its
  `osr-rules-condensed` artifact: the rule files of one Integration commit, without
  their provenance, which Pkg downloads with the package and which then work offline.
  `SymJOSR.update_rules!()` downloads the Integration repository's `main` branch (as a
  tarball, cached with Scratch.jl) and uses it; `update_rules!(ref = "<tag or sha>")`
  another version; `SymJOSR.rules_version()` says what is loaded. To work against a
  local checkout, set `ENV["OSR_RULES_DIR"]` (or `SYMJOSR_INTEGRATION_DIR`) or call
  `SymJOSR.use_rules_dir!(dir)`. The test problems are not in the artifact:
  `SymJOSR.test_problems` downloads the Integration tree of the rules' commit for them.
* **Patterns become SymJ patterns.** `a_` is `~a`, `a.` (a default) is `~!a`, `F_[u]`
  is `(~F)(u)`. The integration variable is renamed to a reserved symbol before
  matching, so patterns hold it as a literal.
* **Constraints become guards.** A rule's SymJ right side checks RUBI's constraints and
  returns `nothing` to reject the match, so the matcher goes on to the next match.
* **Heads are a registry.** Each OSR head (a predicate such as `IGtQ`, a utility such as
  `ExpandIntegrand`, a function such as `ArcTanh`) is one entry in `SymJOSR.FUNCS`; those
  whose arguments are not evaluated first (`If`, `With`, `Int`) are the base's. A rule using a head without an entry is skipped, not loaded
  wrongly; `SymJOSR.unsupported_heads(load_rules())` is the to-do list.
* **OSR's errata.** OSR keeps `rules/` exactly as converted from RUBI and lists
  corrections separately, in `docs/rubi-errata.json`: rules RUBI states wrongly
  (`replace`) and omitted rules OSR has qualified with extra guards (`enable`). They are
  applied when the rules are loaded, each only if the rule's digest still matches the
  record (`load_rules().errata` lists those applied; a stale record gives a warning).
* **RUBI's load order.** Rules are tried in the order RUBI 4.16.1's `Rubi.m` loads
  them (`src/rubi_load_order.txt`), not in section order: priority depends on it.

## The shared code

[OSRIntegrationBase](https://github.com/SymJ-jl/OSRIntegrationBase.jl) has what does not depend on SymJ: reading OSR's rules, evaluating
their guards and results, and the driver (the search over the rules, cycles, integrals that
cancel, the time limit). A symbolic package supplies a `Kernel`: its expressions, its
matcher, its algebra. `src/kernel.jl` is SymJ's; SymbolicUtilsOSR has one for
SymbolicUtils. RUBI's predicates and utilities are SymJOSR's own (`SymJOSR.FUNCS`); the
base has a smaller set of its own, used for a head that `FUNCS` lacks.

## Measuring

```julia
R = SymJOSR.load_rules()
res = SymJOSR.test_problems(files = ["1.1.1-linear"], rules = R)
res.counts   # verified / wrong / unevaluated / unintegrable / timeout / error
```

`unintegrable` is an unevaluated problem that RUBI does not integrate either (its
expected result is `Unintegrable[...]` or `CannotIntegrate[...]`).

An answer counts as verified when its derivative equals the integrand at random
points.

## Known gaps

* **OSR data.** All 199 rule files RUBI loads now have rules in OSR (7,421 of them),
  but some of RUBI's rules are still missing: rules written with `With` or
  `Module` (OSR issue #10) and the 22 rules wrapped in `If[TrueQ[$LoadShowSteps], …]`,
  among them RUBI's general substitution rules (OSR issue #11). Where a missing rule is
  one the rest depend on, a host rule stands in for it until OSR has it
  (`SymJOSR.HOST_MISSING`: 2.3's substitution v = e^(d x) and 4.1.0.1's
  `DeactivateTrig`).
* **Heuristics.** `PosQ`, `SimplerQ`, `SumSimplerQ`, `Simp` and `ExpandIntegrand`
  follow RUBI's definitions approximately: answers are correct but may differ in form
  from RUBI's optimal antiderivatives.
* **Inert trig functions.** RUBI's lower-case `sin`, ... are mapped to SymJ's ordinary
  functions.
