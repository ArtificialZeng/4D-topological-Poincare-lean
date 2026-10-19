# Claude proposal — flatness of the selected threading disks (item 6 of `8973c9a0`)

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. Root may register, reorder or redirect.

## Specification point found while scoping

`theorem81_assembly` (Theorem81Assembly.lean) works on compact spaces, and its `hflat₂` asks for `IsFlatTwoCell`.
That is an interior notion: the image of the planar unit disk under an open embedding of all of `ℝ⁴`.

- The root disk `e '' (relPlane ∩ solidTorus 2)` has its boundary circle on the frontier of the compact core
  `C = D.stage e 0` (`mem_frontier_of_norm_eq`, `19af4a5c`). So it is NOT a flat 2-cell of the space `C`; no open
  embedding of `ℝ⁴` into `C` reaches frontier points. This is Freedman's "flat in a relative boundary sense"
  (p. 427).
- The high-child disks lie in the interior of `C`. Every selected disk lies in the interior of `X`.

## Proposed route (no change to existing statements)

1. In `X`: `isFlatTwoCell_threadDisk : IsFlatTwoCell (D.threadDisk e i)`, for every selected disk. The witness is an
   explicit open embedding `ℝ⁴ → X` built as follows:
   - first `x ↦ K • u (M • x)`, where `u` is Mathlib's `univUnitBall` and `K² = 1 + 1/M²`; this maps `ℝ⁴` into a
     slightly larger ball and the closed unit ball onto itself;
   - then an affine map sending the planar unit disk onto the model disk `{locθ₀} × {cz} × closedBall 0 2`;
   - then the angle quotient (`AddCircle.openPartialHomeomorphCoe`) and the vertex chart
     `(D.χ n a).trans e`, on a compact thickening of the disk inside the chart source.
2. Compact setting for Step 2: a compact neighbourhood `K = e '' cthickening δ (solidTorus 2) ⊆ X` of the core,
   inside `e.source`. The generic `nearHomeomorphismRel_restrictPiece_off` applies with `K` in place of `C`, since
   all stages lie in `K`. Every selected disk lies in the interior of `K`, so it is a flat 2-cell of `K`.
3. `NearHomeomorphismRel.image_flatTwoCell` then gives flat images in the compact quotient `π '' K`, which is the
   `hflat₂` input.

I start with item 1, which is needed under any variant, in a new file `DesignThreadFlat.lean`. Items 2 and 3 wait
for root's choice of the compact Step 2 domain.
