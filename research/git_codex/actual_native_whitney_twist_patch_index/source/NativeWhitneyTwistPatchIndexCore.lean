import NativeWhitneyTwistPatchIndexTarget
import IntegerWholeBoundaryCore
import RectangleTransitionHomotopy

noncomputable section
set_option autoImplicit false
open Set

namespace Poincare4D.ActualNativeWhitneyTwistPatchIndex
open ActualIntegerFramingObstruction (Punctured integerWinding)
open ActualIntegerFrequencyQuotient (multiReading)
open ActualIntegerWholeBoundaryIndex (integerWholeBoundaryIndexTarget_holds)
open ActualNativePatchBoundaryIndex (boundaryBase varyingLinearLoop varyingLinearLoop_winding)
open ActualNativeWhitneyTwistCommonSign (lowerTwistSignAnchor)
open ActualTwistWholeBoundaryIndex (planeOf)

theorem nativeWhitneyTwistPatchIndexTarget_holds : nativeWhitneyTwistPatchIndexTarget := by
  intro X _ _ _ _ β Ψ r V sphereSheet forbidden δ m G B z L _hSource hL hRead
  obtain ⟨b,hb,hModels⟩ := integerWholeBoundaryIndexTarget_holds (1/2 : ℝ)
    (by norm_num) (by norm_num)
  obtain ⟨cm,hModel,hWinding⟩ := hModels m
  let c := varyingLinearLoop L hL (boundaryBase b) cm
  let ρ : C(frontier RectangleRadialExcision.rectangle,Punctured) :=
    c.comp ⟨b.symm,b.symm.continuous⟩
  have hBase (q : frontier RectangleRadialExcision.rectangle) :
      boundaryBase b (b.symm q) = lowerTwistPatchFrontierBase q :=
    Subtype.ext (congrArg (fun p : frontier RectangleRadialExcision.rectangle => planeOf p.val)
      (b.apply_symm_apply q))
  refine ⟨b,hb,ρ,?_,?_⟩
  · intro q
    change L (boundaryBase b (b.symm q)) (cm (b.symm q)).val = _
    rw [hBase q,hModel (b.symm q),b.apply_symm_apply q]
    exact (hRead (lowerTwistPatchFrontierBase q) ClosedBoundaryTwistPatch.e1).symm
  · have hPull : ρ.comp ⟨b,b.continuous⟩ = c := by
      apply ContinuousMap.ext
      intro u
      change c (b.symm (b u)) = c u
      rw [b.symm_apply_apply]
    rw [hPull]
    change integerWinding (varyingLinearLoop L hL (boundaryBase b) cm) = _
    rw [varyingLinearLoop_winding L hL lowerTwistSignAnchor (boundaryBase b) cm,hWinding]
    ring

end Poincare4D.ActualNativeWhitneyTwistPatchIndex
#print axioms Poincare4D.ActualNativeWhitneyTwistPatchIndex.nativeWhitneyTwistPatchIndexTarget_holds
