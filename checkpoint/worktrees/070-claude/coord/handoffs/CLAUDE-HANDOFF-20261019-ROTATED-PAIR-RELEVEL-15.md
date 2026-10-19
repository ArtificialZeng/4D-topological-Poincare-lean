# Handoff 15 — CL-ROTATED-PAIR-RELEVEL: both checkpoints proved

2026-10-19, Claude (Desktop, `agent/claude`). Packet `coord/dispatch/claude-rotated-pair-relevel/`, root decision
`1ab195bc`; ACK `d132f335`. Fixed producer `e6900cf9`, unchanged. All Lean below: official Lean 4.35, exit 0, empty
output, every declaration on `[propext, Classical.choice, Quot.sound]`, no `sorry`/`admit`/`axiom`.

## Checkpoint 1 — local pair permission

Commit **`43f5ffd5`**: `shrinking/WhiteheadRotationPair.lean`, 172 lines, sha256 `6bc213fd…36c52cf3`, receipt
`RECEIPT-14.md`.

- `norm_tubeChart_le_seventeen_sixtyfourths`: `‖(tubeChart (u, z)).2‖ ≤ 17/64` for `‖z‖ ≤ 2`.
- The continuous piecewise-linear cutoff `rotCut r = clamp01 (2 - 2r)`. It is not smooth and is not called smooth.
- `rotIsotopy t (u, z) = (u + t·rotA·rotCut ‖z‖, z)` with explicit inverse `rotIsotopyInv`. Its properties:
  - `continuous_rotIsotopy`: joint continuity in `(t, x)`;
  - `rotIsotopyHomeo t`: each map is a homeomorphism;
  - `rotIsotopy_zero`: `A_0 = id`;
  - `rotIsotopy_of_one_le_norm`: the outer collar `‖z‖ ≥ 1` is fixed for every `t`;
  - `rotIsotopy_snd`: the normal coordinate never changes, so no framing twist;
  - `rotIsotopy_image_stageT`: `stageT` is preserved.
- `rotIsotopy_one_tubeChart`: `A_1 (Φ x) = rotSrc (Φ x)` for every `x ∈ stageT`.
- `rotStage_two_eq`: the rotated second stage is `Φ '' (A_1 '' tubeStage 1)`. `tubeStage_two_eq`: the unrotated one is
  `Φ '' (A_0 '' tubeStage 1)`.

This is a collar-fixed local relative isotopy inside the first stage. It is not an infinite-tower conjugacy.

## Checkpoint 2 — the actual height sub-induction

Commit **`deb52808`**: `shrinking/WhiteheadRotatedRelevel.lean`, 754 lines, sha256 `63f525ba…9e637181`, receipt
`RECEIPT-15.md`.

Build environment: `leancheck-combined-path.sh`, i.e. Claude's dev-objects plus the read-only CL-WHITEHEAD-CANTOR-EXIT
packet `LEAN_PATH`. Further consumed producers: `3e3f92dc` (`exists_ball_avoiding_gaps`, density module).

Pieces and machinery:
- Pieces = actual images of the `e6900cf9` pieces under the original affine hatch maps `hatchHomeoA/B` (homeomorphisms
  `ℂ ≃ₜ ℝ²`).
- `paramPiece_disjoint`, `paramPiece_append_subset_interior`, `diam_paramPiece_le` (`≤ wtr^q/16`), and
  `mem_rotStage_iff_paramPiece`: exact stage membership of hatch points.
- `exists_relevel_finset`, `exists_stage_step` (invariant `StageInv`): actual new Cantor exit values, separation `8ε`,
  gap-free balls through depth `k + q`.
- `stageSeq`, `exists_stage_limit`: geometric steps, tails `≤ 2ε_q`.

**`exists_rotated_subinduction v ε κ`**, `L = gapCentre v`, `k = |v|`. There are `W` with `gapCentre v ∓ W` actual exit
levels and `gapHalfWidth v < W < gapHalfWidth v + ε`, and a height `θ`, such that:
- `θ` is continuous, `|θ - (L + boxHeight W)| ≤ κ`, and `θ = L + boxHeight W` off the hatch interiors;
- `θ = L` on `truncEdge 2`, so the inner-circle longitude keeps its level;
- full clasp separation on `[-1/8, 1/8]`; `InjOn (heightLift θ) spanDomain`; `IsFlatTwoCell (heightLift θ '' truncDisk 2)`;
- all-depth box avoidance: a hatch point in the depth-`j+1` rotated stage has level outside every closed Cantor gap of
  depth `≤ k + j`;
- `Disjoint (heightLift θ '' truncDisk 2) (spanOpenBox 2 L (gapHalfWidth v))`;
- `θ` is injective on the hatch points lying in all rotated stages (property (3) for this disk).

## Remaining assumptions and obligations (explicit, not claimed)

- Multi-disk families and properties (2), (4).
- The signed/ramified tower, as opposed to one repeating elementary Whitehead stage.
- Radial coherence across Cantor branches; the product-radial `X_n` identification of the boxes; the indexing of which
  gap depth goes with which stage. The theorem uses depth `≤ k + j` for stage `j + 1`; root should confirm that
  convention for the final interface.
- Design-to-original-Casson pair transport, standardness, DET, the Poincaré theorem.
