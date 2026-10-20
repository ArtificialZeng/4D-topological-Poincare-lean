# DS-079 STATUS (attempt 2) — CP1 definitions written, blocked on a dependent-index elaboration

This round wrote the actual CP1 layer in `EndCellAdjunction.lean`: `EIdx`, `endIndex`, `endCells`,
`endCellMap`, `endFace`, `endLower` (via `interiorBaseline A ≤ c - A.b/4`), `endInclusion`,
`endCellMap_lower_iff` (the attaching-face iff), `endAttaching` and `endAdjunction` — and compiled it four
times with official 4.35.  No theorem is claimed.

## Exact remaining compiler error (verbatim, attempt1.log)

```
EndCellAdjunction.lean:27:21: error: typeclass instance problem is stuck
  ChartedSpace Euclidean4 ?m.21
  (Instances `ChartedSpace` with metavariables are not resolved.)
```
at `abbrev endIndex (i : EIdx) : Index F c := Sum.inr i`, cascading into every use of `Index F c` /
`cellSpace F c (endIndex …)`.  The section variables determine `P` through `U : Opens P`, and root's own
files use the same header successfully, so the stuck metavariable is an elaboration-order problem in my
`abbrev` (the `Index` abbrev's implicit `{P}` is not unified from `F` when the ascription is not fully
applied).

## Next fix (small, mechanical)

Write the index family fully applied, e.g.
`abbrev endIndex (i : EIdx) : @Index P _ _ U g f₀ f₁ u v N F c := Sum.inr i`
(or state `endCells` directly as
`(i : EIdx) × @cellSpace P _ _ U g f₀ f₁ u v N F c (Sum.inr i)`), which fixes `{P}` and the two
`ChartedSpace`/`TopologicalSpace` instances explicitly; then CP1's iff is the proof already written:

```lean
have hbase : endCellMap q ∈ endLower ↔ g (endCellMap q) ≤ c - A.b/4 :=
  ⟨(interiorBaseline_on_region A (Sum.inr q.1) _ (endCell_subset_region A _ (⟨q.2, rfl⟩))).symm ▸ id,
   (interiorBaseline_on_region A (Sum.inr q.1) _ …) ▸ id⟩
-- then rw [A.cut_eq]; exact A.cut.cellMap_lower_iff (Sum.inr q.1) q.2
```
CP2/CP3/CP4 follow the AllStrataAdjunction template as documented in the previous handoff.

No original source, Codex file, account/model/permission was touched; the original theorem remains
incomplete and unclaimed.
