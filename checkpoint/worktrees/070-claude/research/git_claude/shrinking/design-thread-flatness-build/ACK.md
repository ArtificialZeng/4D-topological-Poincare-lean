# ACK — CL-003-THREADFLATNESS

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. Model ID visible in this session:
`claude-opus-5-5`; reasoning effort visible: `max`.

Packet `coord/dispatch/claude-thread-flatness/BRIEF.md` (integration `40dd7cdc`) received and accepted, as relayed
by the user in chat. Files: new `ChartPlaneFlat.lean` (the producer) and new `DesignThreadFlat.lean` (thread-disk
consequences), plus this directory. The generic work begun under the name `DesignThreadFlat.lean` was uncommitted;
it is moved to `ChartPlaneFlat.lean`, nothing is redone.

Plan:

1. `isFlatTwoCell_chartPlane` (exact packet statement, any topological `X`). The witness is an open embedding of all
   of `ℝ⁴`, `e ∘ coeProd ∘ A ∘ compress M`:
   - `compress M x = √(1 + 1/M²) • univUnitBall (M • x)` maps `ℝ⁴` into a ball of radius `K = √(1 + 1/M²)` and the
     closed unit ball onto itself; each value is a positive multiple of `x`;
   - `A` is the affine homeomorphism `x ↦ (π - 1/4 + c x₃, (cz + c x₂, 2 (x₀ + x₁ i)))`;
   - `coeProd` is the angle quotient on `Ioo (-1/4) (2π - 1/4)`, times the identity.
   Compactness of the original disk `relPlane ∩ solidTorus 2` gives an `ε`-thickening inside `e.source`, and `M`, `c`
   are chosen so that the whole image lies in it. The image of `plane ∩ closedBall 0 1` is exactly
   `relPlane ∩ solidTorus 2`.
2. `threadDisk_flat`: the root case is the producer with `e`; the high children use `(D.χ (k+1) a).trans e` with
   `χe_source`.
3. `threadDisk_image_flat`: the AMBIENT `exists_ambient_homeomorph_disk` (`1473870d`), or
   `exists_ambient_homeomorph` for the root disk, gives `NearHomeomorphismRel (D.designQuotMap e he)` relative to the
   disk; then `NearHomeomorphismRel.image_flatTwoCell`. The compact-core `lemma81_disk` is not used.

Kept as an explicit next obligation, not claimed: the compact-neighbourhood `K` consumer for `theorem81_assembly`.
