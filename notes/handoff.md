# Handoff: the missing-rules plan (written 2026-11-28)

This picks up the work in `notes/missing-rules/README.md`, and its suggested order, steps 1–5. It was written in case the session was interrupted.

## Since then (2026-12-11)

The sections below are as of 2026-11-28 (with a note from 2026-12-04). Since then, #37–#81 are all merged:
- **#37–#39:** `SimplerIntegrandQ`, Euler substitutions, and `integrate(...; timeout)` with per-call state in a ScopedValue.
- **Speed and limits (#40–#45, #56–#62):** the rules are indexed by the function heads their patterns need. SymJ's own computations stop at the time limit (`SymJ.with_time_limit`). A precompile workload was added. Integrands are remembered within one integration, and the cycle test works up to constant factors. A failed `Condition` is a value, not an exception, and polynomial coefficients are cached.
- **Checker (#41, #51):** large `cancel`/`expand` calls are skipped, and a float disagreement is confirmed in exact arithmetic.
- **Utilities RUBI uses, added (#42, #44, #46, #48, #49, #53, #63, #66, #67, #70–#72, #74):** `LinearQ`/`QuadraticQ` of lists, `EqQ` of functions, `AppellF1`, `MonomialQ`, `PolyGCD`, `Expon[u, x, Min]`, `SubstAux`, `HypergeometricPFQ`, `Exponent`, elementary `PolyLog`/`Gamma`/`ExpIntegralE`, `ExpandTrigExpand`, `Divides`, `Factor`, and others. These include the items listed below as "still skipped": `TrigSimplify`, `InertTrigQ` and the tan(v/2) substitution (4.7.5 #72) in #72, and `FunctionOfLog` (3.5 #44) in #74.
- **`ExpandIntegrand` and inert trig (#54, #55, #64, #68, #69, #73, #75, #76):** partial fractions of rational factors, over the roots of quadratics and binomials, in a trig function, and in xⁿ for a symbolic n (RUBI's `SmartApart`). Also `DeactivateTrig`/`FixInertTrigFunction` and `UnifyInertTrigFunction`. `exp` of x no longer counts as rational in x, and a factored form is kept when nothing splits.

**Full suite after #76** (7,870 problems, 15 s each): 7,078 verified, 710 unevaluated, 7 timeout, 61 wrong, 14 error. The `wrong` count differs from the 3 shown in #75's table. The cause was not checked, but it is the same on both sides of each comparison.

**#78–#81: the wrong answers.** Each wrong answer was traced to its first bad step with `notes/harness/dbgsteps.jl`, which checks every rule application of one problem with `_verify`.
- **#78:** inert-trig rules are tried only on integrands RUBI deactivates (`FunctionOfTrigOfLinearQ`). 61 → 26 wrong.
- **#79:** 4.1.0.2 #16, `Int[(a sec)^m (b tan)^n]`, has `b` in neither its guard nor its result. That's right only for `b = 1`, the only value Mathematica's normal forms give it. Here `b` took the rest of the product. A `HOST_GUARDS` entry adds `EqQ[b, 1]`. 26 → 4 wrong. Reported as OSR issue #21, which also lists the rules that a scan found with the same flaw: 4.1.9 #43/#44/#47/#48 (`n2` not tied to `2n`) and 8.1 #69 (`h` unused).
- **#80 (checker):** when `_const_diff` fails, it is tried again with only the x at which the integrand is real. Answers with inverse functions can differ from RUBI's by a constant that changes where the function leaves its real domain (5.1.4a #200, 7.2.4b #26, 7.3.2 #95).
- **#81:** an integrand with non-integer powers of two proportional linear factors (`√(1-cx)·√(cx-1)`) goes to 1.4.1 #74/#75 first. Those rules load after 1.1.1.x, whose rules assume `b c - a d ≠ 0`; 1.1.1.3 #71 had given an answer with derivative 0 (7.2.5 #71).

**Full suite after #81:** 7,138 verified, 712 unevaluated, 7 timeout, 0 wrong, 14 error. This comes from the per-PR runs: #81's run had 3 wrong, and those are the three cases #80 fixes. It was not rerun as one suite.

**Still skipped at load:** 43 rules (`R.skipped`). The largest groups are `InertTrigFreeQ` (9), `Integral` (8), the `PowerOfLinear*` family (6), `Discriminant`/`InverseFunctionOfLinear`/`SubstForInverseFunction` (4), and `pat(::Float64)` (3). The rest are `Root`, `C`, `Expon` in a `MatchQ` pattern, `SubstPower`, `SplitProduct`/`SumBaseQ`, `Factorial`, `RationalFunctionExponents` and `FunctionExpand`.

**Measuring now:** `notes/harness/job2.sh` and `timing2.jl`, the resumable runner that stops stuck jobs, on `notes/handoff-scripts/picks.tsv`. It is split into chunks so each Julia process restarts often, with main and the branch run side by side by `xargs -P 2`. The machine shut down under load on 2026-12-11, so use at most 2 processes.

**After a reboot:**
- Worktrees in the scratchpad under `/private/tmp` are gone: run `git worktree prune` and recreate them.
- Copy `Manifest.toml` into each worktree and run `Pkg.update("SymJ")`. SymJ comes from GitHub main, and an old one fails to precompile with `_PNode has no field literals`.
- If Pkg reports "GC failed", a stray `]` line in `~/.julia/logs/scratch_usage.toml` is the cause (parallel runs append to it).

**macOS file names ignore case:** this file is `notes/handoff.md`. Writing `notes/HANDOFF.md` overwrites it.

## Where things stand

| Step | What | PR | State |
|---|---|---|---|
| 1 | `UnsameQ`: 9.3 #67, `NormalizeIntegrand` | #29 | merged |
| — | Checker: formal match against `expected_result` before the numeric check | #30 | merged |
| 3 | `Complex[a, b]` in patterns, `ComplexFreeQ` | #31 | merged |
| 4 | `TrigReduce`/`ExpandTrigReduce`; no match that splits a repeated base (`sin(x)^2` as `sin·sin`) | #32 | merged |
| — | Backtracking: try the next rule when a sub-integral gives up or is left unevaluated | #33 | merged |
| 2 | Trig products in Mathematica's form (`1/csc → sin`, …), only when the rules give up on the integrand | #34 | merged |
| — | Checker: `Ci`/`Si` of imaginary arguments, π/2 shifts, `r − e` constant numerically | #35 | merged |
| — | Remove the duplicate `_negroot` (precompile error) | #36 | merged |
| 5a | `SimplerIntegrandQ` (9.3 #10) | #37 | open: CI, then merge. The full measurement had not finished (below). |
| 5b | Euler substitutions (9.3 #52–#54) | #38 | open: CI, then merge. #37 and #38 conflict in `test/runtests.jl` (both add a testset at the end) and in `src/SymJOSR.jl` (both add an `include` after `normalize.jl`); resolve by keeping both. |
| — | `integrate(...; timeout)`, per-call state in a ScopedValue (SymJIntegrate's request) | #39 | open: CI, then merge |
| 5c | `InertTrigQ`/`InertTrigFreeQ` (15 more 4.7.5 rules) | none | **Measured, no gains:** 0 unevaluated → verified; 43 unevaluated → timeout. Kept only on the local branch `inert-trig` (648a50d), not pushed. |

**Still skipped and not attempted:** `FunctionOfLog` (3.5 #44), `TrigSimplify`/`TrigSimplifyQ` (4.7.5 #12), `ExpandTrigExpand` (4.7.6 #25, 6.7.6 #25). Their rules are listed by `R.skipped`.

### Why 5c gave nothing

RUBI applies the 4.7.5 rules only to inert trig functions (`sin`, …), which exist only after `DeactivateTrig`. In SymJOSR the inert and active functions are the same (`heads.jl`), so the rules repeat work other rules already do, and only cost time.

## The unfinished measurement (#37, #38)

A three-way run was stopped at 46%. The trig and algebraic sections were done: neither branch solved a problem main doesn't, and the only differences were timeouts (noted on #37 and #38). It was: main at c605c4f (before #34–#36), `simpler-integrand` at b9b0042, and `euler-substitutions` at 4698e63, side by side. It was about 1,840 of 7,870 problems per side. Its outputs are in the session scratchpad (`w27/`), which may be gone.

To redo it, use the scripts in `notes/handoff-scripts/`. They need worktrees for main and the branch, each with a copy of `Manifest.toml` (it is not tracked; `Pkg.instantiate()` otherwise):
- `job.sh CODE SECTION` runs `runpicks2.jl` on one section with `LIMIT=5`, and writes `CODE_SECTION.tsv`. The columns are file, id, status, seconds, and `formal` when the formal check decided it. Edit the `case` lines and the `SP` paths to point at your worktrees.
- `jobs.txt` holds one line per (code, section). Run it with `bash -c 'xargs -P 3 -L 1 ./job.sh < jobs.txt'`. Watch for trailing spaces: `xargs -L` joins a line that ends in a space with the next.
- `trans.py` gives the per-problem transitions against main. Edit the codes in it.
- `chkw.jl LIST` takes, for each problem in a list of `from\tto\tfile\tid` lines, our answer, RUBI's expected answer, and whether the expected answer passes `_verify`. Use it to tell checker artifacts from real wrong answers.
- `fmtest.jl LIST` runs the current checker's formal and constant-difference checks on each problem.
- `dbg109c.jl` records every sub-integral of one integration and checks each numerically. It is how 7.5.1 #109's bad step was found.

**Since #39:** the per-call `Ref`s (`_RULESET`, `_TRACE`, `_DEPTH`, `_STACK`) are gone, replaced by `_state()`, a `CallState` in the ScopedValue `_CALL`. So `dbg109c.jl`, which redefines `_int`, needs `st = S._state()` in place of them. To run `_int` directly, wrap the call in `Base.ScopedValues.with(S._CALL => S._new_call(R, nothing, timeout))`.

`runpicks2.jl` has its own copy of the #30 formal check. Since #35, `SymJOSR._run_problem(expr, R, limit; expected = …)` does the full check itself (formal, numeric, constant difference), so a new harness should call that instead.

## How the measurements were done

These were the user's standing requirements:
- **One PR per topic,** branched from current main.
- **Measure each change before shipping:** tests, `benchmark/apostol.jl`, and the full 7,870-problem test suite against main, with `julia +1.13.4` and the two sides run *side by side*, so machine load affects both alike. Explain each per-problem regression.
- **Confirm a PR's commits** with `gh pr view N --json commits`.
- **No force-push.** To fix a PR's conflict, merge main into the branch.
- **At most 3 Julia processes,** each with `--heap-size-hint=4G`. Other jobs share the machine (load can reach 20), and timeouts at the 5 s limit are then noise.

## Known real wrong answers (not checker artifacts)
- **7.5.1 #109,** `(a + b asech(c x))(e x² + d)²/x³`: since #33, a path RUBI wouldn't take (3.1.3 #12 and #14, then 5.1.2 #1, after 7.5.1 #23's x → 1/x) gives an antiderivative that is correct only where c x > 1, outside asech's real domain.
- **7.3.4 #82,** `(a + b atanh(c x))²(c d x + d)²/x³`: main gives this wrong answer when given about 30 s.

## Open ideas
- **When the rules load (asked 2026-12-04):** done as #45, a PrecompileTools workload. The first `load_rules()` took 12.6 s, 11.5 s of it compiling SymJ code that loading JSON invalidates; with the workload it takes 2.4 s, and the first `integrate` 0.6 s instead of 1.9 s. Building the rules themselves at precompile time was not done: they live in a scratch space that `update_rules!` replaces, and it would save only ~2 s more.
- **Narrow #33's cost:** it turns 432 quick give-ups into 5 s timeouts. Most of its gains come from trying the next rule on a sub-integral's `GiveUp` (variant A alone gained 92 of 144 on the problems that changed).
- **The remaining checker failures:** about 118 answers on main still count as wrong. For many, RUBI's own expected answer fails `_verify` too (AppellF1, branch cuts).
- **Set aside: 7.3.5 #61**, `atanh(d + e x)/(a + b x + c x^2)` (2026-12-15). No rule in RUBI's source or OSR was found that splits the quadratic over its roots with the atanh kept; with that split done by hand it integrates and verifies. In SymJ, `RischIntegrate` handles this integral.
- **Decided: RUBI's AppellF1 answers are kept** (2026-12-15, #111). For `(e sin)^m/(a + b sec)^k` with symbolic `m` (4.5.1.3 #261-#263), 4.1.1.2 #35 gives RUBI's AppellF1 answer, which fails `_verify` at real `x`, where it is on its branch cuts; RUBI's expected answers fail the same way. At complex `x` away from the cuts the derivative equals the integrand. If feedback suggests a change, that rule is the place: return nothing, or a form valid at real `x`.
- **Commit the notes** in `notes/` (`missing-rules/`, `risch-handoff-errors.md`, this file) once the user has reviewed them.
