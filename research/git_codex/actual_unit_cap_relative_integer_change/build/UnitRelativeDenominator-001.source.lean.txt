import UnitRelativeFrontier
import LoopRatioCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapRelativeIntegerChange
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff
open ActualIntegerFramingObstruction ActualFramingCoordinateNaturality
open ActualUnitCapNativeRectangleCoordinates ActualUnitCapNativeRectangleIndex
open ActualNativePatchBoundaryIndex ActualLoopRatioWinding

def rectangleValueHomotopy (g : C(Rect,Punctured)) (b : C(Circle,Rect)) :
    (g.comp b).Homotopy (ContinuousMap.const Circle (g rectCorner)) where
  toFun p := g (rectangleContraction rectCorner b p)
  continuous_toFun := g.continuous.comp (rectangleContraction rectCorner b).continuous
  map_zero_left z := by simp only [rectangleContraction_zero,ContinuousMap.comp_apply]
  map_one_left z := by simp only [rectangleContraction_one,ContinuousMap.const_apply]

/-- The ACTUAL denominator extends nonvanishing over the entire rectangle.
Its boundary winding vanishes by the real convex contraction. -/
theorem rectangle_value_winding_zero (g : C(Rect,Punctured)) (b : C(Circle,Rect)) :
    integerWinding (g.comp b)=0 := by
  calc
    _ = integerWinding (ContinuousMap.const Circle (g rectCorner)) :=
      integerWinding_homotopy ⟨rectangleValueHomotopy g b⟩
    _ = 0 := loopRatioWindingTarget_holds.2.2.2.1 (g rectCorner)

/-- Any genuine framing-data endpoint integer equals the existing loop
winding. No chosen favourable lift or assigned integer is introduced. -/
theorem integerLoopData_value (c : C(Circle,Punctured)) (D : IntegerLoopData c) :
    D.value=integerWinding c := by
  have h := realArgument_independent c D.argument D.lift_phase
  rw [D.endpoint,realArgument_endpoint] at h
  apply Int.cast_injective (α:=ℝ)
  exact (mul_left_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero)) h

end Poincare4D.ActualUnitCapRelativeIntegerChange
#print axioms Poincare4D.ActualUnitCapRelativeIntegerChange.rectangle_value_winding_zero
#print axioms Poincare4D.ActualUnitCapRelativeIntegerChange.integerLoopData_value
