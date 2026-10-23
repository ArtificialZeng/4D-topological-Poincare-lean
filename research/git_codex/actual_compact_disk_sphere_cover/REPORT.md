# Actual compact disk cover by a smooth sphere projection

The frozen `compactDiskSphereCoverTarget` is proved by `Poincare4D.ActualCompactDiskSphereCover.compactDiskSphereCoverTarget_holds`; import `CompactDiskSphereCoverCore`. The literal expanded raw is `actual_compact_disk_sphere_cover` in `CompactDiskSphereCoverRaw`.

For every compact K:Set Complex, including the empty set, the result constructs R>0 and q:CellBoundary3 -> Complex satisfying q(p)=R*CompressionSphere.sxy(p), true ContMDiff SphereModel IPlane infinity q, and K contained in range q. There is no input successful map or coverage premise. The original canonical sphere and its charted-space structure are unchanged.

## Mathematical construction and reuse

The direct suppliers already provide CompressionSphere.sxy(p)=(p[0],p[1]) and its global smoothness through CanonicalCellSphere and actual ambient linear coordinates. These are reused, not reimplemented. No same-type compact-cover theorem was found in these direct supplier modules.

The missing coverage argument is explicit. For z in the closed complex unit disk, use the original Euclidean unit-sphere point (Re z, Im z, sqrt(1-norm(z)^2)). The norm equals one by the real square-root identity and the complex norm identity, and its sxy projection is exactly z. Compact boundedness supplies a positive R with norm(z)<=R for all z in K. Apply unit-disk coverage to R inverse times z and then scale by R. Empty K is handled by the same boundedness theorem, without a Nonempty premise.

The sphere coordinate definitions are existing Claude-authored supplies, and their canonical smoothness is an existing Codex supply; this package's missing cover/scaling proof is Codex relative_three_stage_next. Exact source commits are in SOURCE_PINS.json.

## Real downstream use and limits

For a given globally smooth original e:Complex->X, the fixed sphere map e composed with q is smooth and its image contains e''K. Root owns the actual cross-disk preparation and finite-pair consumer; this package does not duplicate or claim that theorem. In particular q need not be injective or immersive, and e composed with q is not asserted to be an embedded or immersed sphere. The fixed-sheet preparation input only needs its actual smooth map. No original disk, protected geometry, or transversality is silently assumed constructed here.

The complete Whitney/DET/Casson/handle/Poincare chain remains unfinished. This is a geometric source-cover supply, not a disk embedding theorem or Casson standardness.

## Validation and provenance

Target001 was compiled and its SHA frozen before Core. Core001 failed at a square-versus-product polynomial equality; Core002 fixes that equality with ring, preserving the target and explicit construction. The failed source/receipt remain and are excluded from acceptance. Final Raw and all-owned audit verify exact expanded type and transitive standard axioms. VERIFICATION.json records the actual final receipt selection and counts once gates pass; environment/verify.py checks source/snapshot/log/object/environment hashes and target equality without rebuilding dependencies. No supplier, foreign scope, Git history or running author was modified; no push.

Final acceptance evidence: official Lean 4.35.0; Target001/Core002/Raw001/Audit001 all exit 0 and zero warnings. ALL 4 / PRIVATE 0 / GENERATED 0, exact raw/std3/safety and source-bound verification PASS. This is author verification, not an independent semantic acceptance.
