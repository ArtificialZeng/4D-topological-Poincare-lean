import VariableDiagonalTransverse

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGVariablePushOffDiagonal
open Set Function Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionNormalFrame ActualImmersionSelfPairs ActualNormalTransition ActualDoublePointNormalForm
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling ActualSameGPushOffNativeSign

/-- Both consequences concern the SAME actual physical map, tangent transport
and quotient operator already proved by the native chain rule. -/
theorem sameGVariableDiagonalTarget_holds : sameGVariableDiagonalTarget := by
  intro X _ _ _ _ cap _hd P G hfree h z hz hh h0
  have D := actualVariableDiagonalData G hfree h z hz hh h0
  refine ⟨D,congrArg LinearMap.det D.operator,congrArg nativeSign D.operator,?_⟩
  exact variable_transverse_iff_det G hfree h z hz hh h0

theorem actual_variable_diagonal_operator : sameGVariableDiagonalOperatorTarget :=
  sameGVariableDiagonalOperatorTarget_holds

theorem actual_variable_diagonal : sameGVariableDiagonalTarget :=
  sameGVariableDiagonalTarget_holds

end Poincare4D.ActualSameGVariablePushOffDiagonal
#print axioms Poincare4D.ActualSameGVariablePushOffDiagonal.actual_variable_diagonal_operator
#print axioms Poincare4D.ActualSameGVariablePushOffDiagonal.actual_variable_diagonal
