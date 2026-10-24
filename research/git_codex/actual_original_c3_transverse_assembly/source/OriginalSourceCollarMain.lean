import OriginalSourceCollarCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalC3TransverseAssembly
open Set Metric Function Topology

theorem originalSourceCollarTarget_holds : originalSourceCollarTarget := by
  intro m negative x hx
  refine ⟨originalSourceCollar_differentiable m negative x,
    originalSourceCollar_det m negative x, ?_, originalSourceCollar_norm m negative x hx,
    originalSourceCollar_zero m negative x.2⟩
  rw [originalSourceCollar_det]
  exact mul_pos (mul_pos (by linarith) (originalBoundarySpeed_pos negative))
    (sq_pos_of_pos (FiniteKinkPorts.outerRadius_pos m))

/-- Frozen literal raw consumer of the original child-disk collar. -/
theorem originalSourceCollar_exact_consumer :
  ∀ (m : ℕ) (negative : Bool) (x : ℝ × ℝ), -1 < x.1 →
    DifferentiableAt ℝ (originalSourceCollar m negative) x ∧
    sourcePlaneDet (fderiv ℝ (originalSourceCollar m negative) x (1,0))
      (fderiv ℝ (originalSourceCollar m negative) x (0,1)) =
      (1+x.1)*originalBoundarySpeed negative*(FiniteKinkPorts.outerRadius m)^2 ∧
    0 < sourcePlaneDet (fderiv ℝ (originalSourceCollar m negative) x (1,0))
      (fderiv ℝ (originalSourceCollar m negative) x (0,1)) ∧
    ‖originalSourceCollar m negative x‖ = (1+x.1)*FiniteKinkPorts.outerRadius m ∧
    originalSourceCollar m negative (0,x.2) = originalBoundaryCurve m negative x.2 := originalSourceCollarTarget_holds

end Poincare4D.ActualOriginalC3TransverseAssembly
#print axioms Poincare4D.ActualOriginalC3TransverseAssembly.originalSourceCollarTarget_holds
#print axioms Poincare4D.ActualOriginalC3TransverseAssembly.originalSourceCollar_exact_consumer
