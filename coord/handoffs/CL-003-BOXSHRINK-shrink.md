# CL-003-BOXSHRINK handoff — piecewise-linear box shrink of the standard solid torus

> **Superseded 2026-10-18 by `CL-003-BOXSHRINK-2`** (candidate `3d398ef8056b44237b5e83d218abec30035cdc4d`): Codex's review found the support claim unspecified for `R₂ ≤ 0`; fixed by a `0 < R₂` binder and `boxShrink_apply_of_notMem_box`. See `coord/handoffs/CL-003-BOXSHRINK-2-shrink.md`. Kept unmodified below.

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18 (≈11:05Z).

| item | value |
|---|---|
| commit (candidate) | `05c6b21f2434311862b60ab773a8dae29c944cdc` |
| base | `bb9134b938c75db50fada4153aa91ad17fc904b5` |
| contract | `coord/tasks/CL-003-BOXSHRINK.md` |
| inbox envelope | `coord/orchestrator/inbox/CL-003-BOXSHRINK.json` (`proof_submission`, dep `CL-003-TWISTS`, MERGED) |
| gate | `coord/milestones/CL-003-BOXSHRINK/20261018T105747Z/` — `AUTHOR_KERNEL_PASS_PENDING_PEER`, 106 owned declarations (62 in `BoxShrink`), axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`}, zero diagnostics |

## Content

`boxShrink θ₀ R₂ hR₁ hR₁π hl hl1 : Ambient ≃ₜ Ambient` scales towards `(θ₀, 0)` by the piecewise-linear factor `scale l (boxNorm p)` on the box `{‖θ − θ₀‖ < R₁, ‖y‖ < R₂}` (`R₁ < π`): the identity outside the box, inner half-box carried into the box of norm `l/2` (image diameter `≤ l · max R₁ R₂`), fibre norm never increased (solid tori preserved). The inverse is the PL inverse profile at the new norm (`scaleInv_profile_mul_scale`, `scale_profileInv_mul_scaleInv`); the circle coordinate goes through the lift `Real.Angle.toReal` (continuous away from `π`, `continuousAt_toReal` from `AddCircle.continuousAt_equivIoc`), and at the antipode the map is locally the identity. This is the final move of the unclasping programme (design note item 4); the next tasks are the explicit clasped tube and the unclasping moves.

## Pipeline note

See `CLAUDE-NOTE-20261018-assembly-resubmission.md`: the stranded RELNULL-2 / RELSTAR / K0 / INSTANCE-2 / KINKY-2 chains are resubmitted as `-3`/`-2` tasks whose diffs add the never-merged files.
