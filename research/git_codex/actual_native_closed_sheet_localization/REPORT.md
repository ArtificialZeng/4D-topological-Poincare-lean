# Actual native closed-sheet localization

Task: CX-ACTUAL-NATIVE-CLOSED-SHEET-LOCALIZATION, integration contract `33e356532`.
Author: Codex `/root/relative_three_stage_next`. Status: AUTHOR_VERIFIED; no independent acceptance claim.

## Exact result

For any continuous original map `f : C(N,X)` with compact `N` and Hausdorff `X`,
and any actual `e : OpenPartialHomeomorph E X`, construct

```lean
localSheet f e : (f ⁻¹' e.target) → e.source
-- x ↦ e.symm (f x)
```

`actual_native_closed_sheet_localization` proves continuity, closedness **into the
chart-source subtype**, the exact equality test
`localSheet f e x = z ↔ f x.val = e z.val`, range equivalence
`z ∈ range (localSheet f e) ↔ e z.val ∈ range f`, and the full original fiber identity

```lean
(fun x : f ⁻¹' e.target => x.val) '' (localSheet f e ⁻¹' {z}) =
  f ⁻¹' {e z.val}
```

Thus remote original source points are retained, not silently discarded by a source chart.
Hausdorff assumptions on N and E are unnecessary and are not imposed; this includes
the requested compact Hausdorff original sphere and Hausdorff coordinate space.
The result is universe-polymorphic at the individual producer lemmas; the frozen
raw specification uses the project's ordinary `Type` convention.

## Genuine proof suppliers

`ClosedSheetCore.isClosedMap_localSheet_of_isClosedMap` composes the pre-existing
`IsClosedMap.restrictPreimage` (Mathlib/Topology/LocalAtTarget.lean:66) with
`e.toHomeomorphSourceTarget.symm.isClosedMap`. The compact-source application uses
`Continuous.isClosedMap`. The restricted source need not be closed or compact.
No new proper-map theory, geometric input, normal framing, or inverse extension
has been assumed. Fiber and range identities are proved from the actual left/right
inverse identities of the same e.

## Remaining precise consumer obligation

The old `research/whitney_boundary_realization/ActualBoundaryBands.lean:18`
`exists_actual_boundary_band_map` still asks for `f : N → FourSpace` closed in
**all FourSpace**, and globally smooth Euclidean functions δ, χ, S. The present
result is NOT that input and does not assert unrestricted `e.symm ∘ f` is closed.
The inclusion `e.source → E` need not be closed. No consumer can erase that subtype.

Its `WholeStationaryChartClean.lean:17` consumer needs its complete-fiber exclusion
step adapted to the actual relative codomain `e.source`, using the general
`CoreReembedding.StraightArcWholeMove.exists_clean_neighborhood` (:53) there.
Actual local band images must be confined to this chart source; relative open
neighborhoods then lift to ambient open neighborhoods because e.source is open.
The range/fiber identities above transfer the exclusion back to the full original
sheet. Separately, the local δ/χ/S regularity, sheet identities, and corner germs
must be supplied on those retained neighborhoods. `CleanOpenBandMap.lean:23`
currently also uses a globally closed S to form an open complement and needs the
corresponding relative-target formulation. Neither adaptation is proved here.

This closes the topology/localization leaf, not native boundary bands, embedded
Whitney disks, regular-homotopy-to-isotopy, DET, Casson standardness or the original
Poincaré theorem.

## Reproduction and validation

From codex-desk run `python3 research/git_codex/actual_native_closed_sheet_localization/environment/build.py MODULE`
for ClosedSheetTarget, ClosedSheetCore, ClosedSheetRaw, AuditClosedSheet in order.
Existing original-clearing Lean environment is reused; no old dependency bank was rebuilt.
Target was compiled and source-hash frozen before Core was written.
Latest receipts: Target-002, Core-001, Raw-001, Audit-001, all exit 0 and zero warnings.
The initial wrong import-path failure Target-001 is preserved.
Audit checks all 11 owned declarations, including hidden/generated declarations,
transitive axioms within propext/Classical.choice/Quot.sound, no owned axioms,
unsafe/partial/implementedBy substitutions, and exact main/raw/frozen target types.
`#print axioms` of the raw consumer lists only those three standard axioms.
See VERIFICATION.json and build/ receipts/logs. No foreign sources changed.
