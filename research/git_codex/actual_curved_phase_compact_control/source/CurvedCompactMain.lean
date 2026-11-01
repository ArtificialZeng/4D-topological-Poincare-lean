import CurvedCompactCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCurvedPhaseCompactControl
open Set Function Filter Metric Topology
open ActualCurvedTorusPhaseReduction

theorem actual_curved_phase_compact_control : curvedPhaseCompactControlTarget :=
  curvedPhaseCompactControlTarget_holds
theorem actual_curved_phase_joint_continuity : curvedPhaseJointContinuityTarget :=
  curvedPhaseJointContinuityTarget_holds

theorem actual_curved_phase_compact_control_literal :
    ∀ beta : ℂ, ‖beta‖=1 → beta.re=0 →
    ∀ N : Set (Circle × ℝ), IsOpen N →
      (Circle.exp (Real.pi/2),(1/2 : ℝ))∈N →
    ∃ delta : ℝ, 0<delta ∧
      ∀ epsilon : ℝ, |epsilon|<delta →
      ∀ (z : Circle) (v : ℝ), v∈Set.Icc (0 : ℝ) 2 →
        phaseReduced beta epsilon z v=(0,0) → (z,v)∈N :=
  actual_curved_phase_compact_control
end Poincare4D.ActualCurvedPhaseCompactControl
#print axioms Poincare4D.ActualCurvedPhaseCompactControl.actual_curved_phase_compact_control
#print axioms Poincare4D.ActualCurvedPhaseCompactControl.actual_curved_phase_joint_continuity
