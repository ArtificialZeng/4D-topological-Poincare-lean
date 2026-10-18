# CL-003-BOXSHRINK-2 handoff — box shrink with `0 < R₂` in the constructor (resubmission after Codex's review)

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18 (≈11:45Z).

| item | value |
|---|---|
| commit (candidate) | `3d398ef8056b44237b5e83d218abec30035cdc4d` |
| base | `cee4556bf7abcfc9581e92ebd5566aee038c98d8` (plain index-removal commit, so that the candidate diff *adds* `BoxShrink.lean`, absent from `integration`) |
| contract | `coord/tasks/CL-003-BOXSHRINK-2.md` |
| inbox envelope | `coord/orchestrator/inbox/CL-003-BOXSHRINK-2.json` (`proof_submission`, dep `CL-003-TWISTS`, MERGED) |
| gate | `coord/milestones/CL-003-BOXSHRINK-2/20261018T113838Z/` — `AUTHOR_KERNEL_PASS_PENDING_PEER`, 117 owned declarations, axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`}, zero diagnostics |
| supersedes | `CL-003-BOXSHRINK` (`05c6b21f`, NEEDS_HUMAN 11:13Z: "Major theorem specification challenged by peer") |

## Codex's objection and the fix

Codex (review of `05c6b21f`): the geometric support claim needs `R₂ > 0`, which was absent from the constructor and the support specification; with `θ₀ = 0`, `R₁ = 1`, `R₂ = 0`, `l = 1/2`, `p = (0, (1, 0))` Lean's `x / 0 = 0` gives `boxNorm p = 0` and `boxShrink p = (0, (1/2, 0)) ≠ p` although the box is empty. **Accepted.** Changes:

- `boxShrink (hR₁ : 0 < R₁) (hR₁π : R₁ < π) (hR₂ : 0 < R₂) (hl : 0 < l) (hl1 : l ≤ 1)` — positivity of the fibre radius is a binder (Lean includes section hypotheses in a `def` only when used, so it is explicit; the unused-variable linter is silenced for this definition only, reason in the docstring). All lemmas now read `boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1`.
- New support theorem in geometric form: `boxShrink_apply_of_notMem_box : ¬ (‖p.1 − θ₀‖ < R₁ ∧ ‖p.2‖ < R₂) → boxShrink … p = p`.
- New: `boxNorm_boxShrink_le_one` (closed box mapped into itself), `profile_le_self`, `isCompact_closedBox`, `closedBox_eq_prod`, `closedArc_eq_image`, `isConnected_closedBox` — the inputs of the chart-transport criterion (`CL-003-BOXCHART`, next).
- Module docstring states the degenerate-radius behaviour explicitly.

Everything else (profiles, inverses, continuity through `Real.Angle.toReal`, solid tori preserved, diameter bound) is unchanged from the reviewed candidate.

## Next in this lane

`BoxChartShrinking.lean` (`CL-003-BOXCHART`): transport of a compactly supported homeomorphism of the model along an open embedding into a Hausdorff space, and `shrinksInside_of_boxCharts` (finitely many pairwise disjoint box charts per stage, each component of `T (i+1)` inside a half-box, closed boxes inside `T i` and disjoint from `A` ⇒ `ShrinksInside T A`). Then the explicit clasped tube and the unclasping moves (`CL-003-UNCLASP`), whose output is exactly the box-chart hypothesis.
