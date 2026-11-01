import CurvedGlobalTarget
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Constructions.SumProd

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCurvedPhaseGlobalRoot
open Set Function Filter Metric Topology
open ActualCurvedTorusPhaseReduction ActualCurvedPhaseLocalImplicit

theorem phaseMap_isOpen : IsOpenMap phaseMap :=
  isLocalHomeomorph_circleExp.isOpenMap.prodMap (IsOpenMap.id : IsOpenMap (id : ℝ → ℝ))

def phaseNeighborhood {beta : ℂ} (L : PhaseLocalRootData beta) : Set (Circle × ℝ) :=
  phaseMap '' ball phaseBase L.radius

theorem phaseNeighborhood_open {beta : ℂ} (L : PhaseLocalRootData beta) :
    IsOpen (phaseNeighborhood L) := phaseMap_isOpen _ isOpen_ball

theorem phaseNeighborhood_root {beta : ℂ} (L : PhaseLocalRootData beta) :
    (Circle.exp (Real.pi/2),(1/2 : ℝ))∈phaseNeighborhood L :=
  ⟨phaseBase,mem_ball_self L.radius_pos,rfl⟩

/-- The actual product metric and the actual local radius give both strict
coordinate boxes. No injectivity or global inverse of exp is needed. -/
theorem local_ball_box {beta : ℂ} (L : PhaseLocalRootData beta)
    (p : Plane) (hp : p∈ball phaseBase L.radius) :
    p.1∈Ioo (Real.pi/4) (3*Real.pi/4) ∧ p.2∈Ioo (1/4 : ℝ) (3/4) := by
  change dist p phaseBase<L.radius at hp
  rw [Prod.dist_eq,max_lt_iff] at hp
  have ht : |p.1-Real.pi/2|<L.radius := by
    simpa only [phaseBase,Real.dist_eq] using hp.1
  have hv : |p.2-(1/2 : ℝ)|<L.radius := by
    simpa only [phaseBase,Real.dist_eq] using hp.2
  have hrt : L.radius<Real.pi/4 := lt_of_lt_of_le L.radius_small (min_le_left _ _)
  have hrv : L.radius<(1/4 : ℝ) := lt_of_lt_of_le L.radius_small (min_le_right _ _)
  obtain ⟨htl,htr⟩ := abs_lt.mp (lt_trans ht hrt)
  obtain ⟨hvl,hvr⟩ := abs_lt.mp (lt_trans hv hrv)
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
end Poincare4D.ActualCurvedPhaseGlobalRoot
#print axioms Poincare4D.ActualCurvedPhaseGlobalRoot.phaseMap_isOpen
#print axioms Poincare4D.ActualCurvedPhaseGlobalRoot.local_ball_box
