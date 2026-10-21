# Q-region bottom: exact three-input assembly

`Poincare4D.NativeRelativeCriticalSwap.NativeQRegionBottomAssembly.nativeQRegionBottom_of_pball_crossing_large`
proves exactly the original `NativeReachBottomLeaves.nativeQRegionBottom` with
ONLY these explicit named Core inputs:

1. `nativePClosedBallBottom`;
2. `nativeCrossingBottom`;
3. `nativeHiFaceLargeProductReturn`.

These are open mathematical inputs, not hidden facts or new raw hypotheses.
`NativeQRegionBottomAssemblyConsumer.exact_raw_qregion_bottom` spells out those
three inputs and all unchanged original raw quantifiers, then concludes genuine
nonnegative-time descent below a for every point of literal Q on the original W.

The first-face supplier gives a true closed-Q endpoint, either the lower signed
face or height hi₁. The signed face uses the parent's already proved
`NativeBottomQAdapters.nativeSignedQFaceBottom_holds`. At hi₁ the small-product
case uses the already proved `NativeHiFaceSmallProductMiddle` to enter the real
middle, hence the same crossing. The large-product Core input returns either a
point already below a, an actual p closed ball point, or an actual middle point;
HP/HX then finish. All time compositions use the SAME given Phi and map_add.

One radius with the original numerical `radiusControls` is selected INTERNALLY
by the already compiled `PFirstAxialEntry.nativePFirstAxialEntryTarget_holds`.
That one radius is used in every HX call. It is not a successful trajectory
certificate supplied as a raw input. No geometric estimate, high-large return,
P-ball proof, crossing-bottom proof or master bottom assembly is reimplemented.

Reference: original CancelFlowExit.lean1087–1172, factored at its actual
large-product return branch. Original chart/flow/carrier definitions are retained;
no replacement manifold, boundaryless instance, extra trajectory hypothesis or
new axiom is introduced. This conditional assembly does not by itself close
Q-region bottom, full bottom reach, cancellation, DET or original Poincare.

## Actual verification

Run environment/build.py for NativeQRegionBottomAssemblyTarget,
NativeQRegionBottomAssembly, NativeQRegionBottomAssemblyConsumer,
AuditNativeQRegionBottomAssembly. Official Lean4.35.0; existing dependency objects
read only and not rebuilt. Receipts, exact commands, source snapshots, hashes,
logs and compiler exits are kept under build/. ALL-owned std3/safety auditing
includes private/generated declarations, rejects unsafe/partial/implementedBy,
prints the exact raw consumer and checks the actual supplier module identities.
Final receipt: RECEIPT.json. Parent owns all Git commits and master integration.

Only this exclusive scope is written. No Git actions or model calls occurred.
