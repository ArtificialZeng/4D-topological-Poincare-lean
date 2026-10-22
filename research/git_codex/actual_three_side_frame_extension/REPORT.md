# Actual continuous extension across the three original rectangle sides

The raw targets were frozen and successfully compiled before the first core attempt. The exact rectangle is `ClosedBoundaryTwistPatch.rectangle = [0,1] × [0,2]`, and `ThreeSides` is the subset `x=0 ∨ y=2 ∨ x=1`. Both bottom corners are included; the bottom edge interior is deliberately excluded.

## Actual proved producer

Namespace `Poincare4D.ActualThreeSideFrameExtension`; import `ThreeSideFrameCore`.

- `retract : Rectangle → Side`, `continuous_retract`, `retract_fixed`: a genuine continuous retraction fixing every point of all three sides.
- `retractionTarget_holds`: the exact frozen existential retraction target.
- `extendFrame f q = f (retract q)`: extends any REAL-linear automorphism family `f : Side → (ℂ ≃L[ℝ] ℂ)`.
- `extendFrame_fixed`: equality of the WHOLE continuous linear equivalence at every original side point, hence equality on every complex normal parameter. No independent sign/vector agreement is substituted.
- `continuous_extendFrame`, `continuous_extendFrame_symm`: joint evaluation and joint inverse evaluation remain continuous whenever the corresponding original side evaluations are continuous.
- `frameExtensionTarget_holds`, `frameExtensionTarget_expanded`: exact frozen and expanded raw consumer, with no extension hypothesis.

The original side-family input uses joint forward AND inverse evaluation continuity, explicitly visible in the frozen target. It is not an assertion that a pointwise family of linear equivalences is automatically continuous, and it does not assume an extension to the rectangle.

## Construction and reuse

The existing `SquareThreeSideStraightening.straighten` sends the unit square to its explicitly proved triangle and the left/top/right sides respectively to the intervals [0,1], [1,2], [2,3] on y=0. Its triangle inequalities imply every horizontal coordinate lies in [0,3]. Project vertically to y=0 and pull back by `straighten.symm`. The proof uses its existing exact marked-side theorems to show the projected point lies on precisely the original three sides. The scale `(x,y) ↦ (x,y/2)` and its inverse give the literal existing twist rectangle. No old straightening theorem was re-proved.

Bounded reuse search in the canonical bank and original square-straightening supplier found the straightening/triangle/normal-product results, but no existing exact three-side retraction or GL-family extension. No full repository search/rebuild was performed.

## Consumer and honest boundary

This is the continuous three-gluing-side supplier for `ActualPrescribedFramingConsumerSpec.relativeCoordinateMatchingTarget`: the old/new arbitrary quotient frames first produce their actual GL(2,ℝ) comparison on those sides, and this producer extends that FULL comparison. Producing that comparison, checking its actual side continuity, and gluing it with the unchanged complement remain consumer obligations.

In particular, `ActualIntegerFramingData` retains `SmoothNormalCoordinateData`. A continuous retraction/GL extension alone does NOT produce smooth relative normal coordinates. Relative smooth approximation and its exact preservation requirements still need their own existing producers/application. This packet does not claim `relativeCoordinateMatchingTarget`, the original prescribed Whitney integer change, DET, or the full Freedman theorem.

## Evidence

`FINAL_VERIFICATION.json` binds selected official Lean 4.35 source/object/build receipts; `TARGET_FREEZE.json` binds the frozen raw type before Core. `ThreeSideFrameAudit` checks every owned public/private/generated declaration transitively against propext/Classical.choice/Quot.sound, rejects axioms/unsafe/partial/implementedBy, and checks exact raw target types. All unsuccessful or superseded build receipts remain preserved. No foreign source was edited, no models were launched, and no Git staging/commit is performed by this packet until the coordinator requests it.
