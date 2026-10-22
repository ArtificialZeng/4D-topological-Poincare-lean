import RectangleZeroTarget
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Classical
namespace Poincare4D.ActualOldBaselineZeroWinding
open ActualIntegerFramingObstruction ActualLoopRatioWinding RectangleExcisionTakeover

theorem winding_extension_zero (A : C(RectangleRadialExcision.rectangle,Punctured))
    (j : C(Circle,RectangleRadialExcision.rectangle)) : integerWinding (A.comp j)=0 := by
  let : ContractibleSpace RectangleRadialExcision.rectangle :=
    rectangle_convex.contractibleSpace ⟨0, by norm_num [RectangleRadialExcision.rectangle]⟩
  have h := ((id_nullhomotopic RectangleRadialExcision.rectangle).comp_left j).comp_right A
  apply (integerWinding_null_iff (A.comp j)).mp
  simpa using h

theorem rectangleExtensionWindingTarget_holds : rectangleExtensionWindingTarget := by
  refine ⟨winding_extension_zero,?_⟩
  intro A j B
  rw [loopRatioWindingTarget_holds.2.1,winding_extension_zero,sub_zero]

#print axioms rectangleExtensionWindingTarget_holds
end Poincare4D.ActualOldBaselineZeroWinding
