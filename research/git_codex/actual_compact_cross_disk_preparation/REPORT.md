# Actual finite compact cross-disk preparation

Author: Codex root. Eight final actual builds exit 0, zero warnings, exact raw/terminal type checks; all 17 owned declarations (0 private, 3 generated) pass transitive std3 and safety gate. Targets were frozen before their proofs; historical freeze status describes that earlier time. See verification.json and individual build receipts.

## Actual terminal

`Poincare4D.ActualCompactCrossDiskPreparation.compactCrossDiskFamilyPreparationTarget_holds` produces ONE replacement beta of original d, relative to SAME open U, simultaneously meeting each fixed compact plane image in finitely many source parameters on C. No finite intersections or successful beta input is assumed. The single-image terminal also preserves a near-diagonal bound. Exact hypotheses and types are source/CompactCrossDiskTarget.lean and source/FiniteProtectedSheetsTarget.lean; full raw consumers in source/CompactCrossDiskRaw.lean.

One fixed master family is used per step. A common parameter ball preserves all old mixed transversality by finite intersection; finite induction composes replacements on the same U. Smooth sphere source covers of each compact planar K are constructed internally by supplier 7da1e8821, not supplied as successful final assumptions. They are parameter covers, not immersed or embedded geometric dual spheres. Compact finite mixed pairs project to finite actual hit parameters. Empty finite index types are allowed.

## Dependencies and scope

Reuse actual_fixed_sheet_protected_preparation (fixed-sheet finite Sard/generic/boundary stability), actual_mixed_master_stability (old-sheet stability), actual_compact_disk_sphere_cover (7da1e88217f6811f677440fe03a5eb5d3f21fa10), and manifold_relative_immersion/RelativeReplacementComposition. Actual resolved dependency paths are in environment/environment.json and archived per-build snapshots. Existing supplier objects were reused; no clean whole-repository build is claimed.

The terminal assumes C subset U. This does not capture all original collar intersections, does not simultaneously change all disks, and does not prove mixed no_triples. Boundary cleanliness on A means beta(x)=beta(y) implies x=y for the specified boundary test; it is not equality beta=d on A. The actual relative replacement fixes outside U and is a continuous homotopy/germ relation, not a regular homotopy or ambient isotopy. Full prescribed embedded Whitney disks, DET, Casson standardness and original Poincare remain open formalization obligations.

Next meaningful consumer: original cross-disk finite-position producer, with an explicit proof of residual coverage or a stronger original-movability version. Do not treat residual finiteness as full hcross automatically.
