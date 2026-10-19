# DS-079 STATUS — ACK, scope and API probe committed; CP1–CP4 not yet compiled

**No checkpoint claimed.**  The session's remaining context budget was exhausted at the API-mapping stage.
This round really invoked Lean (probe below compiled with exit 0 in the root `actual_finite_end_pair_pasting`
environment) and mapped the exact defs to mirror.

## Confirmed names (probe, no errors)

* `ActualFiniteEndPairPasting.{interiorBaseline, endCell, endAttachmentSource, endAttachmentTarget,
  interiorBaseline_on_region, endCell_subset_region}` exist with the expected signatures
  (`interiorBaseline A : CappedCylinder (U) → ℝ`, `endCell A : EndIndex → Set (CappedCylinder U)`, …);
* `ActualNativeRegionContainment.EndIndex` is the endpoint index family;
* the template to mirror is `AllStrataCommonCut.AllStrataAdjunction.lean`:
  `cells := (i : Index F c) × cellSpace F c i`, `allCellMap q := T.cellMap q.1 q.2`,
  `face := {q : cells // onFace F c q.1 q.2}`, `attaching q := ⟨T.allCellMap q.val,
  (T.cellMap_lower_iff _ _).mpr q.property⟩`, `adjunction := AdjunctionSpace …`, and the
  `unionHomeomorph`/`trace` proofs; `cellSpace`/its instance live in `AllStrataCells.lean`.

## Exact next step (CP1)

Define `EIdx`, `endCells`, `endCellMap`, `endFace`, `endLower` (via `interiorBaseline A ≤ c - A.b/4`),
`endInclusion`, then `endAttaching q := ⟨endCellMap A q.val, ?⟩` where the proof is
`(A.cut.cellMap_lower_iff (.inr q.val.1) q.val.2).mpr` after transporting through `A.cut_eq` and
`interiorBaseline_on_region`/`endCell_subset_region` — i.e. the exact step that needs the statement of
`CutFamily.lower` and of `interiorBaseline_on_region` (not yet inspected).  CP1's iff is then proved in both
directions from the same two lemmas.  CP2 reuses `allCellMap_injective`/`cellMap_embedding` restricted to
`Sum.inr`; CP3 mirrors `unionHomeomorph` with `adjunctionHomeomorphUnionImage` and the lower closedness from
`correction_native_smooth`; CP4 composes with root `endCellPastingHomeomorph`.

## Status

ACK + scope + environment (`actual_finite_end_pair_pasting`) committed; probe compiled; no theorem proved;
original sources untouched; no account/model/permission change; original theorem remains incomplete.
