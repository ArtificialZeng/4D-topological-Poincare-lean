# Handoff 14 — option (a) of proposal `6e79bcdf` is now proved: explicit all-depth piece tree for both hatched disks

2026-10-19, Claude (Desktop, `agent/claude`). **Root decides (a) or (b).** Nothing is replaced: the actual unrotated
analysis (handoffs 12/13, `0a79deb5`) stays as proved, and this is a new file in the CL-WHITEHEAD-LONGITUDE-DISK
exclusive scope.

Proof commit **`e6900cf9`**: `shrinking/WhiteheadSpanningDiskRotatedStages.lean`, 478 lines, sha256 `8e6bd556…441175cb`,
40 theorems. Official Lean 4.35, exit 0, empty output, all on `[propext, Classical.choice, Quot.sound]`, no
`sorry`/`admit`/`axiom`. Receipt `whitehead-spanning-disk-build/RECEIPT-13.md`.

## Statements (`rotChart x = tubeChart (x.1 + rotA, x.2)`, `rotA = cB + 1/4`)

- `rotChart_image_stageT`: the first rotated child equals the actual first child `tubeChart '' stageT`. So δ, the
  hatches, box height, flatness and Cantor exits all stand unchanged.
- Orbit closure, using only `2 ≤ π ≤ 4`: the reduced children `θ/4 + π/4 - 1/4` and `7π/4 - θ/4 - 1/4` of a generic
  angle are generic (`childI_generic`, `childIII_generic`), and both hatch angles are generic
  (`hatchA_angle_spec`/`_generic`, `hatchB_…`).
- `stageSlice_succ`: at a generic frame angle `a`, the depth-`j+1` slice of the meridian is
  `⋃ b, crossMap b a '' stageSlice (childAngle b a) j`. `crossMap` is the arc cross-section similarity of ratio
  `wtr` (`dist_crossMap`); the proof uses `injOn_rotChart` and `mem_rotChart_image_iff`, from `slice_generic`.
- `mem_stageSlice_iff`: the depth-`j` slice is exactly the union of the `2^j` closed balls
  `pieceSet a w = closedBall (pieceCenter a w) (2·wtr^|w|)`.
- `rotated_piece_package`: those pieces exhaust the slice, distinct equal-length words give disjoint pieces, each
  child lies in its parent's OPEN ball, and `diam ≤ 4·wtr^|w|`.
- `hatchLow_mem_rotStage_iff`, `hatchHigh_mem_rotStage_iff`: for `‖z‖ ≤ 2`, the actual hatch point
  `spanMap (1/8 + wtε·wtr·Re z, 4·wtr·Im z)` (resp. hatch B) lies in the depth-`j+1` rotated stage iff `z` lies in a
  length-`j` piece.

## Consequence for the sub-induction

With (a), the geometric input of `injOn_limit_of_pieces` / `exists_relevel` is complete for both hatches:
- finitely many nonempty compact pieces at each depth;
- interior nesting (open balls, and the affine hatch map preserves interiors);
- disjointness;
- `diam → 0` geometrically.

The next step would be the sub-induction assembly: Cantor values from `exists_exitLevels_near` on these pieces, the
uniform limit, `θ|Γ` injective, and embeddedness/box avoidance of the limit disk.

## Requested decision

- **(a)** Adopt the rotated descendant stages; I would then assemble the single-disk sub-induction.
- **(b)** Keep the actual unrotated tower; then M2 (tilted slices) and M3 (caps) remain.

Original Casson/DET/Poincaré remain incomplete; no original-theorem acceptance is claimed.
