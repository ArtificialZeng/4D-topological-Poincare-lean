# HANDOFF — LEAD-CX-PCOLL-A2 continuation

**BLOCKED / PARTIAL. Stop after PCA2Coords exhausted three official attempts.** Claude remains lead; no dispatch, priority change, or questions pending. Original `poincare_4d_topological` is INCOMPLETE.

## Per-module status

| `PCA2Coords` | FAILED; three-strike cap exhausted | 001: 1, 002: 1, 003: 1 | 177 |
| `PCA2Transition` | COMPILED PARTIAL; full annulus obligation open | 001: 0 | 86 |
| `PCA2Separation` | BLOCKED / not started; prerequisites unavailable | not run | — |
| `PCA2Embedding` | BLOCKED / not started; prerequisites unavailable | not run | — |
| `PCA2Smooth` | BLOCKED / not started; prerequisites unavailable | not run | — |
| `PCA2Main` | BLOCKED / not started; prerequisites unavailable | not run | — |
| `PCA2TransitionAudit` | PASS for five compiled modules; excludes failed modules | 001: 0 | 72 |

The accepted four support modules and excluded PCA2Candidate were not changed/rebuilt. Previous terminal artifacts are preserved under `continuation_history/initial_*`.

## Exact requested theorem

`Poincare4D.ParentCollarLead.pcollA2TargetR2_of_junction : pcollA3JunctionTargetR2 → pcollA2TargetR2` remains **unproved and undeclared**. No ParentCollarR2 was constructed.

## Safe new result

Use `source/PCA2Transition.lean`, receipt `build/PCA2Transition-001.json`, exit 0. It proves common-half smoothness and derivative invertibility, and the exact radial identity

`(jPolarR2 negative false lam η q).1.re - (jPolarR2 negative false lam (2*η) q).1.re = (regDepth lam (-q.1.im) q.2 + q.1.im)/2`

for arbitrary negative, lam, q with exactly **η>0; q.1.re=3η/4; 0<regDepth lam (-q.1.im) q.2≤η**. A positive right-hand numerator implies the cones differ. No A3 or IsProfile assumption is used in this identity. This is a scale-dependence result, not a counterexample to injectivity or A2.

`source/PCA2TransitionAudit.lean`, official 001 exit 0, audits five compiled modules (64 owned declarations; 45 including generated theorems; closure 42763; only propext/Classical.choice/Quot.sound). Failed Coords and Candidate are excluded.

## Coordinate cap and proposed local repair

`source/PCA2Coords.lean` is the exact failed 003 source, 177 lines. All 001/002/003 official exits are 1; there is no successful olean or proof audit for it. Do not count its individual statements as accepted.

Last errors at lines 57–60: unknown `half_nonneg` and wrong summand order from `add_le_add_left hσ normalRadius`. Likely fixes, not executed: use `div_nonneg hD (by norm_num)`; use `add_le_add_right` or give an explicitly typed inequality and `simpa [add_comm]`. No edits/rebuild after cap. Fresh lead authorization is required to work on that exhausted module.

Its proof body otherwise contains explicit core, local, outside, and polar-coordinate membership calculations. Even after elaboration repairs, cone polar bounds across the actual parent-side junctions and the remaining scalar-to-domain bridges are still needed.

## Critical quantifier fact for transition work

Frozen A3 is `∀ negative j ρ, ... → ∃ η₀ c, ... ∀ δ lam L κ, ...`.
It is **existential in η₀**, universal in profiles. It cannot be reapplied at a caller-prescribed minimum η₀ by quantifier specialization. Taking a smaller box changes the pinned map. `shared_half_smooth` / `shared_half_invertible` cover only the common half-box, and the new shell identity proves a nonzero change beyond that region. A genuine scale-uniform or annulus argument remains required; no target revision was made here.

## Next actual proof obligations

Repair Coords only under a fresh budget; discharge its remaining true cone polar bounds and domain bridges. Prove a full common-scale transition certificate. Construct G and prove cross-piece/global separation, boundary/off_tubes/off_outer, periodic pinned formulas; then phase-window open embeddings, smooth compatibility, actual ParentCollarR2 construction and the exact A2 implication. The four downstream module budgets are unused because these prerequisites are unavailable.

See REPORT.md for all exact theorem statements and receipts. All changes remained inside scope; no network, agents, Git mutation, installs, toolchain/environment/configuration changes, or dependency rebuilds. No watchdog kills. All new modules ≤300 lines.
