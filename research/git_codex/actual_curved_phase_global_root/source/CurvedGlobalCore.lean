import CurvedGlobalNeighborhood

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCurvedPhaseGlobalRoot
open Set Function Filter Metric Topology
open scoped ContDiff
open ActualCurvedTorusPhaseReduction ActualCurvedPhaseLocalImplicit
open ActualCurvedPhaseCompactControl

theorem curvedPhaseGlobalForLocalTarget_holds : curvedPhaseGlobalForLocalTarget := by
  intro beta hbeta hre L
  obtain ⟨eta,heta,hcompact⟩ := actual_curved_phase_compact_control beta hbeta hre
    (phaseNeighborhood L) (phaseNeighborhood_open L) (phaseNeighborhood_root L)
  let delta : ℝ := min (eta/2) (L.delta/2)
  have hdelta : 0<delta := lt_min (by positivity) (by have h:=L.delta_pos; positivity)
  have hdeta : delta<eta := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdL : delta<L.delta :=
    lt_of_le_of_lt (min_le_right _ _) (by have h:=L.delta_pos; linarith)
  refine ⟨delta,hdelta,hdL,?_⟩
  intro epsilon hepsilon
  have heL : epsilon∈Ioo (-L.delta) L.delta := abs_lt.mp (lt_trans hepsilon hdL)
  have hbox := local_ball_box L (L.branch epsilon) (L.branch_in_ball epsilon heL)
  refine ⟨hbox.1,hbox.2,L.branch_c1 epsilon heL,L.regular epsilon heL,?_⟩
  intro z v hv
  constructor
  · intro hz
    have hN := hcompact epsilon (lt_trans hepsilon hdeta) z v hv hz
    obtain ⟨p,hp,hpmap⟩ := hN
    have hpz : Circle.exp p.1=z := congrArg Prod.fst hpmap
    have hpv : p.2=v := congrArg Prod.snd hpmap
    have hrootp : phaseLift beta epsilon p=(0,0) := by
      change phaseLift beta epsilon (p.1,p.2)=(0,0)
      rw [phaseLift_exp,hpz,hpv]
      exact hz
    have hsame := (L.unique epsilon heL p hp).mp hrootp
    have hmap : (Circle.exp (L.branch epsilon).1,(L.branch epsilon).2)=(z,v) := by
      simpa only [hsame,phaseMap] using hpmap
    exact ⟨(congrArg Prod.fst hmap).symm,(congrArg Prod.snd hmap).symm⟩
  · rintro ⟨rfl,rfl⟩
    have hroot := L.root epsilon heL
    change phaseLift beta epsilon ((L.branch epsilon).1,(L.branch epsilon).2)=(0,0) at hroot
    rw [phaseLift_exp] at hroot
    exact hroot

/-- Primitive entry actually supplies the root IFT data internally. -/
theorem curvedPhaseGlobalPrimitiveTarget_holds : curvedPhaseGlobalPrimitiveTarget := by
  intro beta hbeta hre
  obtain ⟨L⟩ := actual_curved_phase_local_implicit beta hbeta hre
  exact ⟨L,curvedPhaseGlobalForLocalTarget_holds beta hbeta hre L⟩
end Poincare4D.ActualCurvedPhaseGlobalRoot
#print axioms Poincare4D.ActualCurvedPhaseGlobalRoot.curvedPhaseGlobalForLocalTarget_holds
#print axioms Poincare4D.ActualCurvedPhaseGlobalRoot.curvedPhaseGlobalPrimitiveTarget_holds
