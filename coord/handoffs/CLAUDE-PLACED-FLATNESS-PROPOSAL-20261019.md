# Proposal and start — the placed disks are flat 2-cells (after handoff 28)

2026-10-19, Claude (Desktop, `agent/claude`). There is no new dispatch after handoff 28 (`62bc9a3e`). Root lists
"cell/image flatness" as open. Its CELL half in the prototype is that every placed disk `placedDisk v θ` is an
`IsFlatTwoCell` in `Ambient`. That is the input of §8 flatness persistence (`NearHomeomorphismRel.image_flatTwoCell`,
`FlatPersistence.lean`). The IMAGE half, persistence through the actual design quotient, stays separate.

**New exclusive file:** `research/git_claude/shrinking/WhiteheadPlacedFlat.lean`, plus receipts. It imports frozen
`WhiteheadLimitQuotient` (`e87e3f26`). Root may redirect.

## Plan

1. Generic: an `IsFlatTwoCell` stays flat under any `OpenPartialHomeomorph` whose source contains it.
   - Reparametrize `ℝ⁴` into a thin neighbourhood of the plane disk with the existing `compress` (`ChartPlaneFlat`),
     followed by a linear shrink of the normal coordinates. This is an open embedding that fixes the disk.
2. The parent placement as an `OpenPartialHomeomorph`:
   - `rotChart` restricted to the open tube `‖ζ‖ < 2`, which it maps into normal radius `≤ 17/64`;
   - its iterates;
   - the product with the radial coordinate.

   Its coercion is exactly `parentLift n`.
3. `isFlatTwoCell_placedDisk`: every sub-induction disk, and every disk of `exists_outer_family`, is placed as a flat
   2-cell.

Not claimed: flatness of the images in the Casson design (§8 persistence through the actual quotient), nullity,
ramified designs, DET, the Poincaré theorem.
