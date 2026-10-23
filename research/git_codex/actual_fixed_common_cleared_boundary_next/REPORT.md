# Fixed common cleared map: actual native BoundaryData

Task CX-FIXED-COMMON-CLEARED-BOUNDARY-NEXT. Codex `relative_three_stage_next`. Root approved the precise target after inspecting the lowest given-cleared producers. This package closes the particular re-selection problem of independently invoking `originalCleanColumnsPackage` for each family member.

Mathematical context: the same Freedman (1982), pp.382–383 weak disk-move step documented by `whitney_boundary_realization/ENTRY_AND_GAPS.md` and the existing native BoundaryData construction. This package changes the witness quantification needed for finite-family use, not the underlying mathematical route.

## Exact mathematical result

`Poincare4D.ActualFixedCommonClearedBoundary.fixedClearedNativeBoundaryDataTarget_holds` takes the original signed local geometry, a **fixed** `ProtectedGenericDisk B`, the **fixed** round-coordinate map α with its original equality on the closed unit disk, and a **fixed** continuous map `cleared`. Its additional geometric premises are exactly:

```
BoundaryAgreement (originalSphereMap O T a) cleared
  (fun _ : Unit => roundDiskMap B.beta α)
Disjoint (range cleared) (roundDiskMap B.beta α '' ball 0 1)
```

It produces a genuine native `BoundaryData (range cleared) (originalSphereMap Q S b)`. The disk is exactly `globalHalfDiskMap B.beta` on every Base point. It retains the whole native Phi/source/zero interface; original closed/smooth/rank/interior/full-frontier-fiber/germ conclusions; same stationary c/J with full fibers and clean columns; same moving cM; one actual reflection R; the same Er and both complete patched bands/corner germs; and a literal reflected source chart b′ with `b′=cM.trans(R.symm)` and `b′.symm z=cM.symm(R z)`. The final Patch has that exact inverse formula and lies in cM.source.

No successful Phi, source chart, normal collar, BoundaryData, completed move, regular homotopy, normal-data success or same-cleared boundary-neighborhood success is added as a terminal premise. The map cleared is never replaced or chosen internally. The original moving sphere and original disk B are also unchanged. The native opposite-index hypothesis is explicit; this package does not derive it from an algebraic pairing.

## Lowest reusable producers found and consumed

- `ActualOriginalNativeCleanColumns.originalNativeCleanColumnsTarget_holds` is already a given-cleared theorem. From B/α and the actual BoundaryAgreement it constructs same-c/J open agreement, all boundary fibers, source germs, diameter avoidance, native clean three columns, closedness of cleared and the smooth immersed half-disk. Its use in `originalCleanColumnsPackage` had hidden this reusable cut point behind a preceding existential clearing.
- `ActualNativeWholeBoundaryChart.originalWholeBoundaryChartTarget_holds` constructs the full boundary Phi directly from the same fixed B, independently of any clearing. Only true boundary injectivity is used by that existing producer; no global disk embedding is supplied here.
- `ActualHalfDiskInteriorFrontier.halfDiskClearingTransportTarget_holds` transfers the actual round-disk interior avoidance and BoundaryAgreement to the same global half-disk using already-proved image identities.
- The rest of root's `OriginalNativeBoundaryDataCore` (proof 1fc369a28030155339d327441418434c2d848366) is reused on these fixed witnesses: actual moving source, coordinate domains, signed endpoint normalization, same-Er patched native stationary chart, true-domain gluing, reflected moving source match, then the actual native BoundaryData constructor. No `originalCleanColumnsPackage` or single-disk clearing theorem is called by this new proof body.

Exact supplier paths/commits/bytes are in SOURCE_PINS.json. No supplier was modified or recompiled.

## How actual finite-family output enters

For one given family `δ : ι → ℂ → X`, family `BoundaryAgreement original cleared δ` contains both full boundary fibers and all source germs. For a fixed index i with `δ i = roundDiskMap B.beta α`, restriction to the Unit family is a direct consequence of the union definition of `boundaries`: membership in `δ i '' sphere 0 1` maps to the i-summand. Its corresponding `∀ i, Disjoint (range cleared) (δ i '' ball 0 1)` supplies the second premise. Thus all instances of this theorem can use **the same cleared**; it does not make fresh existential choices of that map.

`ActualClearedBoundaryImageGerm.boundaryAgreement_ambient_germ` is already generic in the family index ι. It can supply one ambient agreement neighborhood for all boundaries. That theorem is not re-proved here, and C owns the common-neighborhood package. The present BoundaryData constructor itself only needs the single-index fibers/germs, so it imposes no extra neighborhood premise. Root owns the actual protected family clearing and A owns disjoint source-neighborhood selection.

## Exact remaining work and limits

This package does **not** construct a finite original disk family in FamilyPosition, prove all cross-disk finiteness/no-triples/allowed exits, or complete the simultaneous clearing. It does not choose pairwise disjoint source patches, produce the retained-intersection ledger, or protect an entire prescribed normal dual disk. Those are separate actual geometric consumers. Source-control producer c2b56ddc can be composed later with actual prescribed source neighborhoods; this package does not claim its containment automatically.

The constructed BoundaryData has a directly callable weak continuous compact-source-supported operation. Neither this theorem nor the inherited single-disk theorem proves that the moving homotopy stays immersed/embedded, is an ambient isotopy, gives a framed embedded Whitney disk, proves DET or infinite Casson standardness, or yields genuine handle cancellation/same-W product. The original Poincare theorem remains incomplete. “Original” throughout this package means the full **local signed-geometry** input telescope.

## Verification

Target001 froze before the Core build. Core001 officially compiled with Lean 4.35.0, zero warnings, only propext/Classical.choice/Quot.sound. Target001/Core001/Raw001/Audit001 all officially compile exit 0 with zero warnings. The all-owned audit reports ALL 5 / PRIVATE 0 / GENERATED 2 and validates the exact unchanged target/raw/main and every generated/private declaration. Final source/log/object bindings are in VERIFICATION.json. Build failures, if any, remain preserved. This is author mechanical validation; no new independent global mathematical certification is claimed.
