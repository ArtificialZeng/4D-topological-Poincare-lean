import NativeWhitneyTwistWindingExcisionTarget
import BottomRatioExcision
import RectangleZeroCore
import LoopRatioCore

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.ActualNativeWhitneyTwistWindingExcision
open ActualIntegerFramingObstruction (Punctured integerWinding)
open ActualLoopRatioWinding (loopQuotient loopRatioWindingTarget_holds)
open ActualOriginalBoundaryRatioExcision (oneP bottomRatioExcisionTarget_holds)
open ActualOldBaselineZeroWinding (winding_extension_zero)
open RectangleRadialExcision (rectangle)

theorem nativeWhitneyTwistWindingExcisionTarget_holds : nativeWhitneyTwistWindingExcisionTarget := by
  intro δ m sign hδ hδsmall b hb oldRead newRead oldLoop newLoop ell hIndex
    hEll0 hEll1 hBottom hSide hUpper hLower
  let bC : C(Circle,frontier rectangle) := ⟨b,b.continuous⟩
  let j : C(Circle,rectangle) := fittedRectangleInclusion.comp bC
  let ratio := fittedRectangleRatio oldRead newRead
  have hSideRatio (q : frontier rectangle)
      (hq : q.val.re = 0 ∨ q.val.re = 1 ∨ q.val.im = 2) : ratio q = oneP := by
    apply Subtype.ext
    change (newRead q).val / (oldRead (fittedRectangleInclusion q)).val = 1
    rw [hSide q hq,div_self (oldRead (fittedRectangleInclusion q)).property]
  have hExcision := bottomRatioExcisionTarget_holds (1/2) δ (by norm_num) (by norm_num) hδ
    (by nlinarith) (by nlinarith) b hb ell ratio (loopQuotient newLoop oldLoop)
    hEll0 hEll1 hBottom hSideRatio hUpper hLower
  have hRatio : ratio.comp bC = loopQuotient (newRead.comp bC) (oldRead.comp j) := by
    ext z
    rfl
  have hOld := winding_extension_zero oldRead j
  have hDifference := loopRatioWindingTarget_holds.2.1 newLoop oldLoop
  change integerWinding (loopQuotient newLoop oldLoop) = -integerWinding (ratio.comp bC) at hExcision
  have hNew : integerWinding (newRead.comp bC) = -sign * m := hIndex
  have hRectWind : integerWinding (ratio.comp bC) = -sign * m := calc
    _ = integerWinding (loopQuotient (newRead.comp bC) (oldRead.comp j)) :=
      congrArg integerWinding hRatio
    _ = integerWinding (newRead.comp bC) - integerWinding (oldRead.comp j) :=
      loopRatioWindingTarget_holds.2.1 (newRead.comp bC) (oldRead.comp j)
    _ = -sign * m := by rw [hNew,hOld,sub_zero]
  have hShift : integerWinding newLoop - integerWinding oldLoop = -(-sign*m) :=
    hDifference.symm.trans (hExcision.trans (congrArg (fun n : ℤ => -n) hRectWind))
  calc
    integerWinding newLoop =
        (integerWinding newLoop - integerWinding oldLoop) + integerWinding oldLoop :=
      (sub_add_cancel _ _).symm
    _ = integerWinding oldLoop + sign*m := by rw [hShift]; ring

end Poincare4D.ActualNativeWhitneyTwistWindingExcision
#print axioms Poincare4D.ActualNativeWhitneyTwistWindingExcision.nativeWhitneyTwistWindingExcisionTarget_holds
