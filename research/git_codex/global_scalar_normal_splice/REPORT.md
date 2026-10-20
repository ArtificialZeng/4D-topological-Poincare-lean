# CX-GLOBAL-SCALAR-NORMAL-SPLICE

Author-compiled candidate for the actual whole relative handle critical path. No parent theorem or original Freedman theorem is claimed complete. Root owns commits and final milestone acceptance.

`Poincare4D.GlobalScalarNormalSplice.exists_global_scalar_normal_monotone_splice` takes only `h : ℝ → ℝ`, `ContDiff ℝ ∞ h`, `deriv h 0 ≠ 0`, and `deriv h 1 ≠ 0`. It constructs one globally smooth `k : ℝ × ℝ → ℝ` and `0 < η < 1/4` with:

- `k (t,0) = t` for every real t.
- `k (t,ν) = t` on the whole band `1/4 ≤ t ≤ 3/4`, and whenever both `1/4 ≤ |t|` and `1/4 ≤ |t-1|`.
- For `|ν| ≤ η`, the exact original height law `h (k (t,ν)) + ν = h t` whenever `|t| < η` or `|t-1| < η`.
- For all `t ∈ Icc 0 1` and `|ν| ≤ η`, the actual time derivative `fderiv ℝ k (t,ν) (1,0)` is positive.
- For every `|ν| ≤ η`, the fiber `fun t => k (t,ν)` is `StrictMonoOn` on `Icc 0 1`.

The first checkpoint is also exposed as `exists_global_scalar_normal_splice`. The general smooth fixed-axis compactness argument is `exists_scalar_normal_strictMonoOn`.

Both local calibrations are constructed internally by the existing scalar inverse-function producer. The supported-displacement product theorem is imported directly. The existing compact-bump endpoint proof is credited and adapted to `(c,0) : ℝ × ℝ`, with disjoint endpoint supports. No four-dimensional surrogate, supplied calibration, supplied cutoff, or supplied inverse is introduced. The compact-axis derivative argument is credited to the existing same-tube monotonicity source.

Validation: official Lean 4.35.0. Run `python3 build.py GlobalScalarNormalSplice GlobalScalarNormalMonotonicity Audit` from this folder to reproduce the changed-module checks. Final successful receipts are `GlobalScalarNormalSplice-002`, `GlobalScalarNormalMonotonicity-003`, and `Audit-001` under `build/`. All five owned declarations, including any private/generated declarations found by module ownership, pass transitive axiom checks with only `propext`, `Classical.choice`, and `Quot.sound`. The audit rejects owned axioms, unsafe/partial declarations, and implementedBy. There are no sorry/admit shortcuts. Ordinary unused-tactic linter warnings remain in the monotonicity module. Earlier failed attempts and their exact source/log hashes are retained.

An independent read-only semantic check found no gap; it did not run a second build and does not constitute final project acceptance. See `PROVENANCE.json`, `source-manifest.json`, and `successful-receipts.json` for exact local bindings.

Remaining parent obligations: nonzero endpoint derivatives alone do not imply `k([0,1],ν) ⊆ [0,1]`; for example h(t)=t forces k(t,ν)=t−ν near endpoints. Actual inward endpoint signs and local h monotonicity must supply endpoint bounds where needed. Construction of the actual whole W-valued map, native local inverse, retained middle avoidance, full intersection law, finite separation, and handle exchange remain with the parent. No such premise has been smuggled into this scalar producer.
