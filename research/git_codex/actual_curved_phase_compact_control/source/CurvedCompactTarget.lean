import CurvedPhaseMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCurvedPhaseCompactControl
open Set Function Filter Metric Topology
open ActualCurvedTorusPhaseReduction

/-- Arbitrary open-neighborhood control on the entire compact phase domain.
There is no integer frequency or successful perturbed-root input. -/
def curvedPhaseCompactControlTarget : Prop :=
  ∀ beta : ℂ, ‖beta‖=1 → beta.re=0 →
  ∀ N : Set (Circle × ℝ), IsOpen N →
    (Circle.exp (Real.pi/2),(1/2 : ℝ))∈N →
  ∃ delta : ℝ, 0<delta ∧
    ∀ epsilon : ℝ, |epsilon|<delta →
    ∀ (z : Circle) (v : ℝ), v∈Set.Icc (0 : ℝ) 2 →
      phaseReduced beta epsilon z v=(0,0) → (z,v)∈N

/-- Actual continuity in epsilon and in the independent Circle/real phase. -/
def curvedPhaseJointContinuityTarget : Prop :=
  ∀ beta : ℂ, Continuous (fun p : ℝ × (Circle × ℝ) =>
    phaseReduced beta p.1 p.2.1 p.2.2)
end Poincare4D.ActualCurvedPhaseCompactControl
#print axioms Poincare4D.ActualCurvedPhaseCompactControl.curvedPhaseCompactControlTarget
#print axioms Poincare4D.ActualCurvedPhaseCompactControl.curvedPhaseJointContinuityTarget
