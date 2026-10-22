# Development probe provenance — CL-ACTUAL-SIGNED-REFERENCE-CAPS

**None of these files is evidence.**
- Evidence is only the official `environment/build.py` receipts in `build/` (`ReferenceCaps-001`, `GateReferenceCaps-001` and the four freeze receipts).
- Every probe ran the SAME `lean` binary and `LEAN_PATH` as `environment/environment.json`, through `dev-probe-runner.py` (240 s / 5 GiB self-watchdog). The probes wrote no receipts.

## What was NOT preserved

The proof was developed in one scratch file, `P1.lean`, that grew step by step.
- The file was **edited in place** between runs.
- Its output file was **overwritten on each run**.

So the intermediate FAILING sources and logs of those runs are **not preserved**. This breaks the standing rule to copy every failing run to a `fail-*` file before editing. The table below lists those runs from the session transcript only. It is a summary, not an original log, and nothing here reconstructs one.

| dev run | step under development | result (from the session transcript) |
|---|---|---|
| P1 #1 | sphere maps, gnomonic chart | 4 errors. A proof placeholder could not be synthesized in `hsm_sphereOf`. `positivity` failed on a norm that `simp` had unfolded. `field_simp` left a goal in `gnoInv_gno`. `continuous_gno` had a type mismatch. Also 2 linter warnings |
| P1 #2 | same | errors. The placeholder again. `gnoInv_gno` had "no goals". A goal was left in `gno_gnoInv`, partly because my text-patch script misapplied |
| P1 #3 | same | errors. The placeholder in `show`. A goal was left in `gno_gnoInv` |
| P1 #4 | same | 1 error. In `gnoInv_gno`, `simp` normal form `1/2 ↦ 2⁻¹` no longer matched the stated hypothesis |
| P1 #5 | same | exit 0 |
| P2 #1 | block maps | 3 errors. `field_simp` did not clear the `a*d - b*c` denominators (they had been reordered) |
| P2 #2 | block maps, algebra lemmas | 3 errors. The same `field_simp` failure |
| P2 #3 | block maps, cone map, the two cap identities | exit 0 |
| P3 #1 | gnomonic glue, chart contraction | 2 errors. `ContinuousOn.smul` did not unify with a lambda. `smul_smul` hit an unreduced `A (c • w)` |
| P3 #2 | same | 1 error. `positivity` on a beta-unreduced `≠ 0` goal |
| P3 #3 | same | exit 0 |
| P3' | smooth maps into the sphere, coordinate smoothness | exit 0 |
| T1 | API name check | 1 error: `reflection_sub` unknown. It needs `Mathlib.Analysis.InnerProductSpace.Projection.Reflection` and the name `Submodule.reflection_sub`. The source is preserved unchanged as `dev-T1-…lean`; see below |
| T2 | API name check with the import | exit 0 (log not preserved) |
| P4 #1 | germ lemma, first half | errors. `λ` is a keyword, so `λ'` and `Lλ` do not parse. One type mismatch |
| P4 #2 | same | 1 error: a `HasFDerivAt` stated at `0` was expected at `τ 0` |
| P4 #3 | germ lemma, complete | 2 errors. `hasFDerivAt_id'` does not exist. `simp` did not rewrite the CLM-to-LM coercion of `comp` inside `det` |
| P4 #4 | same | exit 0 |
| P5–P8 | cap lemma and both charts; whole handles and target 1; the adapter; the raw consumer | exit 0 on the first run each |
| Gate | all-owned gate probe | exit 0 |

## Files kept here

| file | what it is |
|---|---|
| `dev-T1-api-check-reflection-unknown.lean` | the ORIGINAL T1 source, unchanged |
| `dev-T1-api-check-reflection-unknown.REEXECUTION.log` | a **re-execution** of that unchanged source, made after the fact to give a genuine log of the failure. It is NOT the log of the original run, which was not saved |
| `dev-T2-api-check-reflection-import.lean` | the original T2 source (exit 0; log not preserved) |
| `dev-final-proof-probe.lean` / `.log` | the last proof-probe state and its original log (exit 0). It equals `source/ReferenceCaps.lean` minus the module docstring |
| `dev-final-gate-probe.lean` / `.log` | the gate probe and its original log (exit 0). The official gate moves the audit to the END of the file and otherwise matches |
| `dev-probe-runner.py` | the scratch runner |
