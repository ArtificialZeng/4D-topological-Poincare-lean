import ActualVariableEulerSum
import BoundaryIntegerDegreeMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGVariableFieldEuler
open Set Function Metric Topology
open scoped Manifold ContDiff BigOperators
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualSameGGlobalPushOff ActualSameGGlobalSignedPushOff ActualSameGPushOffNativeSign
open ActualSameGVariablePushOffCollisions ActualSameGVariablePushOffDiagonal
open ActualBoundaryIntegerDegreeBridge ActualIntegerFramingObstruction

/-- The genuine variable collision geometry and genuine fixed native signs
are internally supplied. The final identity reads TRUE physical derivatives
on the actual variable hit set and then the actual field boundary integer. -/
theorem actualVariableFieldEulerFromDataTarget_holds : actualVariableFieldEulerFromDataTarget := by
  intro X _ _ _ _ cap hc P G hfree oX D h δ A hh hZ hb hreg
  obtain ⟨V⟩ := variablePushOffCollisionsFromDataTarget_holds X cap unitDisk P G D h δ A
  obtain ⟨N⟩ := globalSignedPushOffFromDataTarget_holds X cap hc P G hfree oX
    D δ A.delta_small A.delta_nonzero
  have hTotal := actual_variable_native_total A V N hfree hh hZ
  have hDiff : ∀ z ∈ ComplexNormalIndex.zeroSet 1 h, DifferentiableAt ℝ h z := by
    intro z _
    exact hh.contDiffAt.differentiableAt (by simp)
  have hInteger := actual_normal_index_integer 1 h zero_lt_one
    hh.continuous.continuousOn hZ hb hDiff hreg
  exact ⟨{
    collisions := V
    hit_finite := V.source_finite hZ
    diagonal_operator := actual_operator_diagonal hfree hh
    left_operator := actual_operator_left A hh
    right_operator := actual_operator_right A hh
    hit_det_nonzero := actual_variable_det_nonzero A V N hfree hh hreg
    native_total := hTotal
    boundary_total := by rw [hTotal,hInteger] }⟩

/-- Internal-D compact unit-disk factory. It retains every real primitive
field requirement and does not manufacture an original prescribed field,
Gamma graph, ambient linking zero or vanishing obstruction. -/
theorem actualVariableFieldEulerTarget_holds : actualVariableFieldEulerTarget := by
  intro X _ _ _ _ cap hc P G hfree oX
  obtain ⟨D⟩ := sameGGlobalPushOffTarget_holds X cap unitDisk
    (isCompact_closedBall (0 : ℂ) 1) P G
  exact ⟨D,actualVariableFieldEulerFromDataTarget_holds X cap hc P G hfree oX D⟩

end Poincare4D.ActualSameGVariableFieldEuler
#print axioms Poincare4D.ActualSameGVariableFieldEuler.actualVariableFieldEulerFromDataTarget_holds
#print axioms Poincare4D.ActualSameGVariableFieldEuler.actualVariableFieldEulerTarget_holds
