# Actual cleared boundary image germ

Both frozen target modules and the actual original consumer are proved. Final receipts: BoundaryImageGermTarget001, NativeBoundaryImageGermTarget001, BoundaryImageGermCore002, BoundaryImageGermMain001, BoundaryImageGermRaw001 and AuditBoundaryImageGerm001. All final builds have zero warnings. The all-owned audit passes ALL17/std3/safety, private 0, generated 2. This is an author-verified candidate; independent semantic acceptance is pending.

## New compactness theorem

`Poincare4D.ActualClearedBoundaryImageGerm.compact_boundary_image_germ` works for arbitrary-universe compact N and Hausdorff M, continuous f/g:N→M and an arbitrary set C in M. Its only geometric inputs are complete boundary-fiber equivalence on C and equality germs g=f at every source point mapping into C under f. Neither C compact/closed nor g injective is required.

The proof constructs U = interior {x | g x = f x}. Every original C-fiber lies in U by its given equality germ; complete C-fiber equivalence gives the same statement for g. The complement of U is compact. Hence the images of this complement under f and g are closed in M, and their union has open complement V. This single V contains all of C. Any f- or g-preimage of a point in V must lie in U, which proves, for every y in V and every source point x, g x = y iff f x = y. It also gives membership in range g iff membership in range f throughout V. Thus remote source branches cannot enter V under either map.

The result is strictly the requested whole-target-neighborhood upgrade: it retains every fiber, not only range equality at individual boundary points or a restriction of one source chart. The finite-family specialization `boundaryAgreement_ambient_germ` uses the existing full `BoundaryAgreement`; in fact this helper does not need the family to be finite. The frozen family target also covers empty finite families.

## Actual original consumer

`nativeClearingImageGermTarget_holds` destructs the actual `nativeClearingConclusion` and keeps its same clearing map g, disk delta, original map f and protected set P. Its existing `BoundaryAgreement` supplies the new ambient open V containing the entire original delta image of the unit sphere, together with all-source fiber equivalence and range equivalence. All original disjointness, relative homotopy, pointwise protection, boundary fibers/germs and proper regular step remain in the conclusion.

`originalBoundaryImageGermTarget_holds` directly consumes the genuine `originalSingleDiskClearingTarget_holds` from proof commit 8a08e78afe6a98e14f65c0870abd397640debc08. The full original W/B/normal-sphere/round-disk telescope is unchanged except that its final clearing conclusion is strengthened. The original replacement neighborhood V, Bnew, alpha, delta, finite exceptional set, Position, exit point and the same actual clearing map remain. No successful image-neighborhood premise is added upstream.

The literal raw theorem `actual_original_clearing_boundary_image_germ` expands the final result explicitly as the actual cleared map and ambient open Vboundary, with both fiber and range equivalence. Three other raw theorems expose the generic, existing-BoundaryAgreement and native-clearing specializations. The compiled audit checks all four raw types against their target theorems. `verify_evidence.py` additionally compares the original telescope bytes after only the named final-conclusion replacement.

## Boundaries and evidence

The new neighborhood is an arbitrary ambient open set containing the entire boundary. This scope does not produce a uniform collar width, a geometric boundary chart satisfying `BoundaryData.stationary`, an embedded final surface, ambient isotopy, DET, Casson or the original Freedman/Poincare theorem. The actual original source sphere's compactness is used; no global SecondCountable or boundaryless assumption is added to the original ambient X.

Both targets were genuinely compiled and frozen before the Core proof. The single failed Core001 attempt is retained: Lean inferred the wrong set in `interior_subset` from an equality-shaped goal; Core002 specifies the actual source equality set explicitly. No proof premise was changed. There are no other failed builds or warnings in this scope.

All original logs and source-bound receipts remain; byte-for-byte `.output.txt` copies are included in the commit manifest. The audit includes both generated declarations (including the generated equation for the imported boundary union recorded as owned by the Main module). It rejects nonstandard axioms, owned axioms, unsafe/partial declarations and implementedBy substitutions. Direct original-clearing supplier source/object/receipt pins are recorded in SOURCE_PINS.json; existing reference objects were reused without a dependency-bank rebuild or audit. No foreign-scope edit, new model, Git-index use during proof development or public push occurred.
