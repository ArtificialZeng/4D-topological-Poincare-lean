# Actual integer boundary class: original geometric correspondence

The suspected old-versus-new prescribed-class gap is closed for the project's explicit ORIGINAL sheet/arc/corner prescription. The proof is pointwise native equality, not a newly chosen class or another homotopy. It does not assert that an arbitrary free normal frame is Whitney framed.

The key source fact is `actualFrontierLift B sg p` in C3 `WholeBoundarySectionFinal.lean`: it casts `frontierNativeCurve E sg p` to the boundary base of B. The curve itself depends only on the original two-sheet data E, the sign sg, and the actual physical frontier parameter p. It does not depend on B's interior or on an arbitrary new frame. `LiteralTheta theta` fixes the lift to this exact curve. The actual replacement retains the boundary base, so the transported old lift equals the SAME original geometric curve in the native TOTAL tangent bundle.

## Actually proved

Namespace: `Poincare4D.ActualIntegerBoundaryClass`.

- `integerOriginalBoundaryClassTarget_holds` consumes the actual all-integer `multiFittingLaws`, `multiInsertionLaws`, exact same-map equality, and literal original theta. It proves `OriginalGeometricBoundaryClass B B' theta` and the value of `integerInsertedSigma` as the genuine normal quotient of the fixed original geometric curve. No supplied success homotopy, coordinate matching, winding, zero framing, new normal frame or new collar is required.
- `OriginalGeometricBoundaryClass.native` retains native vectors pointwise on the ENTIRE frontier, including every original corner blend. `.total` additionally verifies equality in the actual tangent TOTAL bundle using real boundary base equality; it does not compare model vectors over unrelated points.
- `.lower_middle` is the literal original signed `lowerNativeLift`, defined by the native differential of `normalSlice O T a` applied to `canonicalNativeNormal γL`. It is the real tangent-to-first-sheet prescription.
- `.upper_middle` is the literal original `tubeCoordinateLift` of the quarter-turn of `E.edges.F.V.normal`. No favorable upper-side frame is newly chosen.
- `.zero_corner` and `.one_corner` retain both original actual corner columns for BOTH incident edges. `.zero_germ` and `.one_germ` retain actual ambient open source germs of the original disk at the two corners.
- `actual_upper_unchanged_germ` proves that the ENTIRE upper edge, including its vertices, has the same ambient open disk germ. It derives this from original fitting: every frontier point in the replacement strip is a lower point with time strictly between 0 and 1, hence cannot be an upper point. Thus the upper normal-side prescription still belongs to the SAME unchanged upper collar, not just the same boundary values.
- `integerOriginalBoundaryClass_raw_consumer` expands the unchanged frozen raw target. `original_zero_boundary_class` specializes it to the SAME `ZeroPrescribedCorrection.disk`, frequency, original theta and circle parametrization. It does not choose another correction.

The existing `IntegerPrescribedData` supplier already proves genuine quotient nonzero and continuity. This packet does not duplicate those proofs. The pointwise actual-class identity and that supplier are complementary: new tangent planes differ on the lower inserted strip, but the fixed original tangent-to-sheet vector has been proved to remain nonzero in the new normal quotient.

## Why a new old-style collar is unnecessary

`WholeCollar` records the whole boundary immersion and agreed actual corner germs. It does not require the original normal-only ribbon expression everywhere. The new integer collar correctly has this more general type. Requiring a new `ProtectedGenericDisk` based on the OLD `OpenWholeCollar` would incorrectly force unchanged inward tangent planes on the twisted lower strip. This proof makes no such requirement; it retains the actual replacement, fixed original geometric boundary curve and actual unchanged corner/upper germs.

## Scope and remaining geometry

PASS: literal original boundary-class correspondence on the actual all-integer replacement; full original frontier curve; actual lower/upper prescriptions; original vertices/corner germs; genuine unchanged upper germ; direct same-zero-selected-disk quotient consumer.

Still separate: constructing the original theta/EndpointCompatibility from still earlier raw geometry if not already supplied; smooth representative and zero extension (other active suppliers); prescribed first-column thickening (C2); full nonzero-radius attaching-tube parameter markings; compatible finite plumbing and normal neighborhood; embedded Whitney disks, Whitney move and handle cancellation. This theorem does not prove uniqueness of every possible independently reparametrized 'canonical framing', and does not claim a whole attached framed pair from boundary-class equality alone.

## Validation

The target was frozen and successfully elaborated before Core. Every failed elaboration attempt is preserved. The accepted Core is `IntegerBoundaryClassCore-006`; failures were Bool/rewriter normalization and an initially uninstantiated implicit target type, not replacements of mathematical hypotheses. Geometry001 and Consumer001 are actual zero-warning official Lean 4.35.0 successes. `FINAL_VERIFICATION.json` records the final module-origin all-owned standard-three-axiom/safety gate, exact expanded-type equality, and current source/object/receipt bindings. No foreign mathematics, model process, GUI, or shared Git index was modified to obtain this result.

Final gate: **ALL24**, 0 private / 3 generated, 4 math modules + audit, all 5 accepted builds exit 0 / zero warnings. Frozen raw main equals its expanded consumer. Direct import/source/object/success receipts are checked for IntegerPrescribedConsumer, WholeCanonical and ZeroPrescribedTarget.
