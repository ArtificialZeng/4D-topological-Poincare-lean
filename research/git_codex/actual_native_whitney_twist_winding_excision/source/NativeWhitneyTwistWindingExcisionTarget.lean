import BottomRatioTarget
import RectangleZeroTarget
import LoopRatioTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.ActualNativeWhitneyTwistWindingExcision
open ActualIntegerFramingObstruction (Punctured integerWinding)
open ActualWhitneyCircle (circleTime)
open ActualLoopRatioWinding (loopQuotient)
open ActualOriginalBoundaryRatioExcision (oneP)
open RectangleRadialExcision (rectangle boundaryPoint)
open RectangleExcisionTakeover (rectangle_closed)

private theorem fittedRectangleInclusion_mem (q : frontier rectangle) : q.val ∈ rectangle := by
  simpa only [rectangle_closed.closure_eq] using q.property.1

/-- Literal inclusion of the rectangle frontier into the same closed rectangle. -/
def fittedRectangleInclusion : C(frontier rectangle,rectangle) :=
  ⟨fun q => ⟨q.val,fittedRectangleInclusion_mem q⟩,
    continuous_subtype_val.subtype_mk fittedRectangleInclusion_mem⟩

/-- The actual two native coordinate reads supply a pointwise punctured quotient. -/
def fittedRectangleRatio (oldRead : C(rectangle,Punctured))
    (newRead : C(frontier rectangle,Punctured)) : C(frontier rectangle,Punctured) :=
  ⟨fun q => ⟨(newRead q).val / (oldRead (fittedRectangleInclusion q)).val,
      div_ne_zero (newRead q).property (oldRead (fittedRectangleInclusion q)).property⟩,
    ((continuous_subtype_val.comp newRead.continuous).div
      (continuous_subtype_val.comp (oldRead.continuous.comp fittedRectangleInclusion.continuous))
      (fun q => (oldRead (fittedRectangleInclusion q)).property)).subtype_mk _⟩

def nativeWhitneyTwistWindingExcisionTarget : Prop :=
  ∀ (δ : ℝ) (m sign : ℤ), 0 < δ → δ ≤ 1/8 →
    ∀ (b : Circle ≃ₜ frontier rectangle),
      (∀ z, (b z).val = boundaryPoint (1/2) z) →
    ∀ (oldRead : C(rectangle,Punctured)) (newRead : C(frontier rectangle,Punctured))
      (oldLoop newLoop : C(Circle,Punctured)) (ell : C(unitInterval,Punctured)),
      integerWinding (newRead.comp ⟨b,b.continuous⟩) = -sign * m →
      ell 0 = oneP → ell 1 = oneP →
      (∀ q : frontier rectangle, ∀ hq : q.val.re ∈ Icc (0 : ℝ) 1,
        q.val.im = 0 → fittedRectangleRatio oldRead newRead q = ell ⟨q.val.re,hq⟩) →
      (∀ q : frontier rectangle, q.val.re = 0 ∨ q.val.re = 1 ∨ q.val.im = 2 →
        newRead q = oldRead (fittedRectangleInclusion q)) →
      (∀ z : Circle, 0 ≤ z.val.im → loopQuotient newLoop oldLoop z =
        ell (projIcc 0 1 zero_le_one (((circleTime z : ℝ)-1/2)/δ+1/2))) →
      (∀ z : Circle, z.val.im ≤ 0 → loopQuotient newLoop oldLoop z = oneP) →
      integerWinding newLoop = integerWinding oldLoop + sign * m

end Poincare4D.ActualNativeWhitneyTwistWindingExcision
#print axioms Poincare4D.ActualNativeWhitneyTwistWindingExcision.nativeWhitneyTwistWindingExcisionTarget
