# Actual new disk / original first-sheet transversality — precise next target

## Duplicate eliminated

Do NOT dispatch DS213 to recompute the model crossing derivative. It already exists for the genuine completed patch, including the top cutoff, and for the positive reflected patch.

- `ClosedBoundaryTwistPatch.crossing_derivative` / `crossing_bijective` in C2 `actual_closed_boundary_twist_patch/source/PatchGeometry.lean`, sealed `2012d905e98163e53594228c97547440a42b964f`.
- `ActualPositiveBoundaryTwist.sheetReadingPlus_eq` in C4 `actual_positive_boundary_twist/source/PositiveGeometry.lean`. The actual positive sheet reading is IDENTICALLY the old sheet reading on all source points. The two last fields of positiveGeometryAt already retain the same derivative and bijectivity.
- In this scope `SheetCrossingConsumer.existingModelCrossingTarget_holds` actually compiles, with no assumptions beyond flatTime(tau)=1/4 and flatTime'(tau)>0. It handles the literal SAME fitting `patch sg` for BOTH Bools. There is no model call or re-proved derivative.

The actual first sheet is x2=x3=0. Reflection T flips x1, which is a sheet-tangent coordinate; it fixes x2 and x3. Thus the two signed models have EXACTLY THE SAME first-sheet normal derivative at the new crossing:

`D(normalProjection o patch sg)_(tau,1/2)(a,b) = (-pi*d*a, pi*d*a/2+b/2)`, where d=deriv flatTime tau.

Its matrix in the standard ordered source/normal coordinates is `[[-pi*d,0],[pi*d/2,1/2]]`; its determinant is `-pi*d/2<0` for BOTH signs. This determinant computation is the elementary consequence of the already-proved exact derivative; it is not presented here as a new Lean theorem or as an ambient intersection-sign theorem. In particular the opposite normal-section Euler indices at (tau,1/4) do NOT imply opposite signs for these new disk-sheet crossings at (tau,1/2).

## Genuinely missing raw native theorem

Compiler-checked `source/SheetCrossingTarget.lean`, namespace `Poincare4D.ActualSheetCrossingTransversalitySpec`.

`NativeOriginalSheetCrossing room tau epsilon beta` literally quantifies both Bools, uses the actual source point `z=sourceMap tau epsilon (tau,1/2)` and the actual original first-sphere point `p=room.sphere.chart (1/2,extraTransverse sg epsilon)`. It requires producing the exact equality

`h : normalSlice O T a p = beta sg z`

and the native complementary tangent-range statement

`IsCompl (mfderiv IPlane JFour (beta sg) z).range (((ActualImmersionSelfPairs.tangentTransport h).toContinuousLinearMap.comp (mfderiv ActualNativeTwistRoom.sphereModel JFour (normalSlice O T a) p)).range)`.

This uses the ORIGINAL whole normalSlice sphere and its actual native derivative. It is not a chosen arbitrary coordinate sheet, an assumed successful transverse pair, or an Euler sign certificate. Native target fibers are explicitly transported along the proved meeting equality.

`nativeSheetCrossingTarget` inputs are the original X/O/T/Q/S/a/b/A/gamma/E/W/F/N/B; an actual room/U/tau/epsilon/eta/V/D; 1/4<tau<3/4; the real flatTime/positive-derivative equalities; existing fittingData/nativeLaws; eta>0; D open with rectangle subset D. Output is NativeOriginalSheetCrossing for THE EXACT `replacement room tau epsilon eta D`. It applies to ANY such D/eta selected by the existing C4 construction, so the global C2 ledger's witnesses remain usable. No desired transversality, chart derivative bijection, or desired plane identification is a premise.

`originalNativeSheetCrossingTarget` separately freezes the whole original-data telescope with only an original ambient open U containing the selected midpoint. It internally returns room/fitting/insertionLaws and this true native crossing. That final target is still UNPROVED here.

## One genuine compiled consumer

`SheetCrossingConsumer.same_fitting_native_crossing_consumer` actually compiles. Given the missing local target as an EXPLICIT function parameter, plus the exact existing same-fitting hf/hn/hg and real tau clauses, it calls existing `extension_domain` and `actual_insertion_laws` and returns the SAME replacement with BOTH full insertionLaws and original-sheet native crossing. This is a truthful conditional consumer, not discharge of the missing local producer. The conditional parameter is not an axiom and is not hidden in a structure.

This consumer is directly compatible with the current C2 global post-insertion ledger: C2 owns all self-pairs and whole-sheet incidence, not this new crossing transversality. One can instead apply a proved local theorem to the eta/D already chosen by C2; no second existential replacement selection is needed.

## Exact required geometric leaves and reusable API

1. Model complement after actual scaling. Reuse the derivative/bijectivity above; `ChartCore.affine_hasFDerivAt` is the actual epsilon scalar identity on Four. Since epsilon>0 from hf, range(D(affine o patch sg)) is complementary to the first-two-coordinate sheet plane. Do not re-prove trigonometric derivatives. This elementary linear algebra is a possible small DS leaf ONLY if the native producer actually needs a separately named lemma; do not dispatch a duplicate model task just to keep a worker busy.
2. Identify the ORIGINAL sheet tangent. `ActualNativeTwistFitting.affine_crossing` gives the literal chart crossing point. `room.sheet_values` identifies the actual first-two-coordinate chart parameterization with `normalSlice O T a o room.sphere.chart` on a genuine OPEN neighborhood. Differentiate the local equality. The SphereRoom chart and inverse are native smooth, so its derivative is bijective; this identifies the actual whole sphere's tangent range, not just set membership in the sheet.
3. Push complement through actual native room and source changes. `ChartCore.room_mdifferentiable room` supplies `mfderiv_injective` and `mfderiv_surjective` at genuine chart-source points (already used by C4 native_patch_rank). `DerivativeCore.replacement_derivative` supplies the exact new global-map derivative, including native tangent cast and actual inverseSource derivative. `SourceCore.sourceHomeomorph`, `sourceMap_rank`, and `ReplacementGeometry.inverseSource_rank` give the actual smooth source change; finite equal dimensions make its derivative surjective as well. Compose these real linear isomorphisms, retain the original sheet tangent correspondence, and transport complementary ranges.

These are bounded finite-dimensional differential/linear-algebra tasks using already-available original charts. There is no need for new Sard, global general position, local flatness or DET. Native halfspace target remains intact; no BoundarylessManifold X assumption is permitted. Some care is needed with type-level tangent casts and model names, so the WHOLE native bridge is better suited to the current Codex/C2 follow-up than to an unscoped scalar-only DS request.

## Evidence and honest limits

SheetCrossingTarget001 and SheetCrossingConsumer001 are actual official Lean4.35 exit0, zero-warning builds, with all displayed declarations depending only on propext/Classical.choice/Quot.sound. Both receipts and immutable sources/environment snapshots are preserved. The target file contains definitions only; the consumer proves exact existing model reuse and a conditional assembly. The native producer is NOT proved. DIRECT_SOURCE_PINS binds only six selected direct source/object/successful receipt triples; no foreign source, active C2 scope, DS212 scope or dependency bank was modified/recompiled.

No full ambient orientation sign, old/new disk self-pair theorem, prescribed boundary section, relative Euler difference, Whitney framing, disk embedding or full Freedman/Poincare theorem is claimed. Full native intersection sign further needs the real source/chart/first-sphere orientation choices and their determinants; DS212 source orientation and existing native ambient orientation are relevant later, not silently assumed here.
