# CX-ACTUAL-NATIVE-INTERIOR-PAIR

Proof commit: `ef3649436c8e43eb4605c0ffd7e14e6cd2f47cb7` on `agent/codex`.
Author: Codex subagent `/root/progress_claude`, **not external Claude**.
Scope: `research/git_codex/actual_native_interior_pair/` only.
Status: author-verified, ready for immediate consumer development; independent
milestone acceptance is separate.

## Actual result

`Poincare4D.ActualNativeInteriorPair.nativeInteriorLiteralPairHomeomorph A p`
is the genuine original-W local pair from the original low sublevel plus the
entire original `A.cut.cellMap (.inl p)` to the actual initial corrected
sublevel in the same closed native R₂ region. The corrected function is
`interiorInitialValue A p x = g x + interiorCorrection (D := A.DI p)
(q := A.qI p) (x,0)`.

`nativeInteriorLiteralPair_outer_fixed` proves the exact identity seam needed
by `finiteClosedRegionPairHomeomorph`; it takes the actual source subtype and
`x.val ∉ interior (nativeInteriorRegion A p)`.

The region is compact and closed, contained in the original old map, and
pairwise disjoint from all distinct interior regions. Both the entire
original cell and the correction kernel are strictly inside it. The region
lies at actual native interior points, from `F.interior.interior`; no global
boundaryless-W assumption is present.

## Important exact interfaces

* `nativeInteriorRegion A p` = range of `nativeInteriorPoint A p` on the
  closed R₂ model ball of the same original χ.
* `nativeInteriorRegion_isCompact`, `nativeInteriorRegion_isClosed`.
* `nativeInteriorRegion_subset_originalMap`.
* `nativeInteriorRegions_pairwise_disjoint`.
* `nativeInteriorRegion_in_nativeInterior`.
* `interiorKernel_subset_interiorRegion`.
* `whole_original_interior_cell_subset_interiorRegion`.
* `nativeInteriorSource_original_cell` is the literal map equality.
* `nativeInteriorLiteralPair_apply` gives the coordinate-level actual map.

Import `InteriorPairGeometry`. Existing objects are in this scope's
`objects/`; prepend that directory to the existing consumer environment.
Precise full exported types are printed in `build/Audit-002.log`.

## Evidence

Official Lean **4.35.0**, release commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
Six mathematical sources plus Audit compiled with **zero warnings**.
All **69** owned declarations, including private/generated declarations,
passed transitive standard-three-axiom and unsafe/partial/implementedBy/
owned-axiom checks. Exact successful source hashes and commands are listed
in `verification.json`. No whole-library rebuild was performed.

## Next consumer and retained obligations

Root is assembling all-index finite original-region pasting. On an interior
region, use old-map separation to identify the sum of actual interior
corrections with the one `interiorInitialValue` here; outside all interiors,
strict kernel and cell containment provide the unchanged original low cut.
The same original-map separation keeps original end cells fixed. Then
compose the end-region local pairs and actual upper transport
`198393cc4927b09df1f5c07f64f9c979880b96ab`.

This scope does **not** prove that finite global pasting, distinct-value
iteration, infinite proper assembly, Whitney/2–3 handle cancellation,
proper h-cobordism product, DET, Casson standardness, smoothing, or the
original theorem.
