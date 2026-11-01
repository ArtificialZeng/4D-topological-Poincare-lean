import CurvedPhaseMain
import Mathlib.Analysis.Calculus.ImplicitContDiff

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCurvedPhaseLocalImplicit
open Set Function Filter Metric Topology
open scoped ContDiff
open ActualCurvedTorusPhaseReduction

/-- A genuinely common small parameter, with actual phase root and regularity.
No integer frequency, chosen root or derivative-success premise. -/
structure PhaseLocalRootData (beta : ℂ) where
  delta : ℝ
  delta_pos : 0 < delta
  delta_lt_one : delta < 1
  radius : ℝ
  radius_pos : 0 < radius
  radius_small : radius < min (Real.pi/4) (1/4)
  branch : ℝ → Plane
  branch_zero : branch 0 = phaseBase
  branch_smooth_zero : ContDiffAt ℝ ∞ branch 0
  branch_c1 : ∀ epsilon ∈ Ioo (-delta) delta, ContDiffAt ℝ 1 branch epsilon
  branch_in_ball : ∀ epsilon ∈ Ioo (-delta) delta, branch epsilon ∈ ball phaseBase radius
  root : ∀ epsilon ∈ Ioo (-delta) delta, phaseLift beta epsilon (branch epsilon) = (0,0)
  unique : ∀ epsilon ∈ Ioo (-delta) delta, ∀ p ∈ ball phaseBase radius,
    phaseLift beta epsilon p = (0,0) ↔ p = branch epsilon
  regular : ∀ epsilon ∈ Ioo (-delta) delta,
    (fderiv ℝ (phaseLift beta epsilon) (branch epsilon)).IsInvertible

def curvedPhaseLocalImplicitTarget : Prop :=
  ∀ beta : ℂ, ‖beta‖ = 1 → beta.re = 0 → Nonempty (PhaseLocalRootData beta)
end Poincare4D.ActualCurvedPhaseLocalImplicit
#print axioms Poincare4D.ActualCurvedPhaseLocalImplicit.curvedPhaseLocalImplicitTarget
