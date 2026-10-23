# CX-ACTUAL-CORNER-EDGE-NDR

The exact original target is proved: for every finite signed block, the entire literal `edge sign` in `PositiveBoundary sign` carries actual `RelativeMappingCylinderCollapse.NDRData`. The only input is `n` and `sign`; no successful collar, NDR, chart, or reembedding object is an input.

Import `CornerEdgeNDRMain`; use `Poincare4D.ActualCornerEdgeNDR.actualCornerEdgeNDRTarget_holds`. The constructed data are `actualEdgeNDR n sign`.

The original outer collar is restricted to the normal rim. We prove its closed embedding into the original positive boundary, that its initial strip has open image, and that its zero-face range is exactly the original edge. The corrected/raw whole-image transport is explicit; the marking maps are not identified pointwise. In collar depth `r`, the distance is `min (2*r) 1`. The motion replaces `r` by `(1 - s*cutoff(1/2,3/4,r))*r`, leaves the rim coordinate unchanged, and is the identity outside the closed three-quarter collar. The proof uses the actual inverse only on the actual collar image.

`CornerEdgeNDRConsumer` retains the original collar formulas, the support statement, actual nonemptiness of every edge (including the zero-kink case), and a resident one-kink NDR with a fixed edge point. The immediate consumer is the whole-negative-face block collapse in C's separate `actual_block_negative_face_collapse` scope.

Final validation: 10 final official Lean 4.35 modules, all exit 0 and zero warnings; ALL70/private0/generated24; full raw/defeq/std3/owned safety PASS. Validation is author verification, not independent semantic acceptance. Exact latest receipts, hashes, full raw definitional equality, all-owned standard-axiom/safety counts, and the preserved failed attempts are recorded in VERIFICATION.json. No supplier source or object was rebuilt, no foreign scope edited, no remote push made.

This proves this original corner-edge NDR leaf. It does not prove the reembedding theorem 4.4, the infinite Casson construction, embedded Whitney/DET, actual handle cancellation, or the original Poincare theorem. Downstream whole-negative-face and full-seam constructions have their own receipts and are not claimed as this package's proofs.
