# Original signed corner coordinates — full frozen target proved

Task: CX-ACTUAL-ORIGINAL-SIGNED-CORNER-COORDINATES. Author: Codex subagent `relative_three_stage_next`. This package proves the target frozen by specification commit `f3da447be0d0ce73c0410c61c0c63a257aec0515`; it does not change that target or the unsigned stationary result.

## Result and exact premises

`Poincare4D.ActualOriginalSignedCornerCoordinates.originalSignedCornerCoordinateTarget_holds`
proves `Poincare4D.ActualOriginalCornerCompatibilityNext.originalSignedCornerCoordinateTarget`.
The expanded consumer is `actual_original_signed_corner_coordinates`.

For the actual original protected disk B, matched edges E, whole collar W, fixed whole-frontier ambient partial chart Phi, fixed original stationary source chart c, fixed right source chart cM, and the SAME cleared sphere, let:

- delta = Phi.symm composed with the original global half-disk map;
- chi = Phi.symm composed with the original right sphere and cM.symm;
- sigma = Phi.symm composed with the cleared sphere and c.symm.

The result is the literal positive product of the two fourth-column volumes
`volumeCovector (boundaryColumns delta chi e) (fderiv R sigma e I)`, for e = -1 and e = +1.

The original chart-source/lens-zero hypotheses, the two closed-axis inverse clocks, and the original cleared-sheet source germs remain exactly as frozen. The final hypothesis is the existing geometric cooriented-index condition
`actualCoorientedArcIndex ... gammaL 0 + actualCoorientedArcIndex ... gammaL 1 = 0`.
It remains an explicit upstream obligation. This package does not replace it by a freely assigned pair of labels and does not claim to construct globally paired intersections.

Neither chart is selected again. No positive source or ambient orientation is assumed. No stronger full inverse-variation formula is required of either fixed source chart. No successful corner volume, corner germ, open clock, full chart-global smoothness of the cleared sphere, or EndpointCompatibility is inserted into the final telescope.

## Actual proof, with every orientation factor retained

1. `OriginalSourceOrientation` and `OriginalComplexSourceOrientation` use the actual sphere variation and the fixed c/cM. The longitudinal derivative is exactly 2, proved from the closed interval clock using uniqueness of derivatives within that interval, including its endpoints. The imaginary transverse coefficient is nonzero by actual source-chart rank. Its continuous nonzero value has positive endpoint product. Its individual sign is unrestricted.
2. `OriginalAmbientFrameOrientation` and `OriginalAmbientFrameFactor` transport the original right-tube four-frame through the actual derivative of Phi.symm. Continuity is proved using TOTAL tangent-bundle sections, followed by the real product tangent-bundle trivialization. It is not inferred from untransported tangent-coordinate values. The resulting real determinant is continuous and nonzero on the entire original right arc, so its endpoint product is positive. Actual chart-target membership is derived from B's original whole-frontier data.
3. `OriginalJointCoordinateFactor` consumes the existing actual intersection/normal factorization, cancels the nonzero paired normal determinant, and transports the original joint determinant through the same ambient derivative. This yields the actual frame factor times the original endpoint normal determinant.
4. `OriginalSourceDerivativeTransport`, `OriginalCoordinateDerivativeTransport`, `OriginalCanonicalSheetMatrix`, and `OriginalComplexJointAlgebra` identify the canonical native sheet columns with the ACTUAL complex-coordinate derivatives. The proof uses a source-chart inverse only on its genuine open source. The cleared sphere is replaced by the original left sheet only through its given local source germ.
5. `original_endpoint_coordinate_factor` proves at each actual endpoint t = 0 or t = 1:

   intersectionDet(D sigma, D chi) * (4 * bLeft(t) * bRight(t))
   = frameFactor(t) * endpointDelta(t).

   Every factor is a defined derivative or determinant of the same original maps. The source factors' positive endpoint products and the ambient frame's positive endpoint product imply that the coordinate intersection determinants have opposite signs whenever the genuine native cooriented indices cancel.
6. Root's original endpoint-clock package proves the four literal column identities. At the right endpoint the radial map reverses the stationary tangent. `corner_volume_eq` therefore identifies V(-1) with the first coordinate intersection determinant, and V(+1) with the negative of the second. Their product is positive.

## Direct suppliers and collaboration boundary

- Frozen signed contract: `f3da447be0d0ce73c0410c61c0c63a257aec0515`, sibling `actual_original_corner_compatibility_next/source/OriginalSignedCornerTarget.lean`, SHA-256 `17b449436662acd4e57aa8bbc5e7e2c6e17a5c16844b282c305a4e4fcf839be4`.
- Actual source-chart geometry: right-source proof `9df36749a79a023b393ed1a5e313ceffa2298106`; this package uses its original ribbon regularity and beta identities, not its stronger source-chart choice as a new hypothesis.
- Root endpoint clocks: proof `3b23f3aaac7b3722428b37854a963e389f7ecedd`, handoff `43ed1a97313872ef3b1ac796c27f34e013ba730d`, sibling `actual_original_corner_endpoint_clocks`. Its actual geometry supplier is `e129c193e5107b1f0aa56cdcd0cfb87e7ad16209`.
- Original native intersection determinant: `actual_endpoint_intersection_coefficients/source/EndpointIntersectionTarget.lean` and its proved consumer; cooriented conversion: `actual_cooriented_boundary_pair/source/CoorientedBoundaryCore.lean`.
- Native right-frame and genuine total-tangent continuity: codex-2 `actual_native_endpoint_orientation/source/{ActualFrameNormalContinuity,ActualFrameSphereContinuity,ActualPreferredChartFrame,EndpointFrameBlock}.lean`.
- Existing reference corner determinant identity: project `research/whitney_boundary_realization/CornerNormalGauge.lean`. This is the actual ordered determinant convention consumed by the local circular corner patches.

The endpoint clock and geometry packages have separate authors. Their reuse here is not an independent semantic review of them. No supplier source was edited or rebuilt.

## Reproduction and honest scope

Use the pinned official Lean 4.35.0 and `python3 environment/build.py MODULE`. `environment/materialize_overlay.py` restores only the recorded existing DifferentialGeometry cache links, refusing overwrites; it performs no mathematical rebuild. Sources, exact failed attempts, compiler logs, environment snapshots and receipts are retained. Final receipts and all-owned audit are listed in VERIFICATION.json. The expanded raw theorem is textually identical to the frozen contract, and the audit additionally compares their elaborated types.

The next real consumer is the local circular band pair and its common moving-normal reflection. This result supplies their missing product-sign producer. It does not itself produce the full patched corner germs or the whole boundary band pair. It does not prove prescribed framing over the whole disk, an embedded Whitney disk, Disk Embedding Theorem, infinite Casson standardness, the same-W handle cancellation/product, or the original four-dimensional topological Poincare theorem.
