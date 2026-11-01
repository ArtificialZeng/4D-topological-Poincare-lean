import GenuineTorusAlgebra

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapGenuineTorusCount
open Set Function Filter Metric Topology
open ActualIntegerFrequencyTwistPatch EndpointFlatTwistStrip
open ActualCurvedTorusPhaseReduction ActualCurvedPhaseLocalImplicit ActualCurvedPhaseGlobalRoot
open ActualIntegerGeneralPhaseFibers

/-- Actual genuine model hits, with no old linear-sheet count in the argument.
Regularity of the defining-function derivative is the separate next leaf. -/
theorem model_torus_finite_count {beta : ℂ} (L : PhaseLocalRootData beta)
    (delta : ℝ) (hG : globalBranchControl L delta)
    (epsilon : ℝ) (he : |epsilon|<delta) (m : ℤ) :
    (modelTorusHits beta epsilon m).Finite ∧
    Nat.card (modelTorusHits beta epsilon m)=m.natAbs ∧
    ∀ q∈modelTorusHits beta epsilon m,
      m≠0 ∧ 1/4<q.1 ∧ q.1<3/4 ∧ 1/4<q.2 ∧ q.2<3/4 ∧
      0<deriv flatTime q.1 := by
  have hD := hG.2.2 epsilon he
  have hphi : 0<(L.branch epsilon).1 := by linarith [hD.1.1,Real.pi_pos]
  have hphi2 : (L.branch epsilon).1<2*Real.pi := by
    linarith [hD.1.2,Real.pi_pos]
  have hcount := actual_integer_general_phase_fibre_count m (L.branch epsilon).1 hphi hphi2
  refine ⟨?_,?_,?_⟩
  · rw [modelTorusHits_eq_fibre L delta hG epsilon he m]
    exact hcount.1.image _
  · exact (Nat.card_congr (modelPhaseFibreEquiv L delta hG epsilon he m)).symm.trans hcount.2.1
  · intro q hq
    have hcoord := modelTorusHits_coordinates L delta hG epsilon he m ⟨q,hq⟩
    have hu := hcount.2.2 q.1 hcoord.2
    refine ⟨hu.1,hu.2.1,hu.2.2.1,?_,?_,hu.2.2.2⟩
    · rw [hcoord.1]
      exact hD.2.1.1
    · rw [hcoord.1]
      exact hD.2.1.2

end Poincare4D.ActualUnitCapGenuineTorusCount
#print axioms Poincare4D.ActualUnitCapGenuineTorusCount.model_torus_finite_count
