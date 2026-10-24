import OriginalBoundaryOrientationMain

/-! The actual outward radial collar of the original child disk. Its coordinate
order (outward t, boundary r) is checked by an actual derivative determinant.
This does not declare the quotient Sum a manifold. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalC3TransverseAssembly
open Set Metric Function Topology

def originalSourceCollar (m : ℕ) (negative : Bool) (x : ℝ × ℝ) : ℂ :=
  (1 + x.1) • originalBoundaryCurve m negative x.2

def originalSourceCollarTarget : Prop :=
  ∀ (m : ℕ) (negative : Bool) (x : ℝ × ℝ), -1 < x.1 →
    DifferentiableAt ℝ (originalSourceCollar m negative) x ∧
    sourcePlaneDet (fderiv ℝ (originalSourceCollar m negative) x (1,0))
      (fderiv ℝ (originalSourceCollar m negative) x (0,1)) =
      (1+x.1)*originalBoundarySpeed negative*(FiniteKinkPorts.outerRadius m)^2 ∧
    0 < sourcePlaneDet (fderiv ℝ (originalSourceCollar m negative) x (1,0))
      (fderiv ℝ (originalSourceCollar m negative) x (0,1)) ∧
    ‖originalSourceCollar m negative x‖ = (1+x.1)*FiniteKinkPorts.outerRadius m ∧
    originalSourceCollar m negative (0,x.2) = originalBoundaryCurve m negative x.2

end Poincare4D.ActualOriginalC3TransverseAssembly
#print Poincare4D.ActualOriginalC3TransverseAssembly.originalSourceCollarTarget
