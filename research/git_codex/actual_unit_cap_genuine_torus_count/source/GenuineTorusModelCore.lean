import GenuineTorusReadingJet

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapGenuineTorusCount
open Set Function Filter Metric Topology
open ActualIntegerFrequencyTwistPatch EndpointFlatTwistStrip
open ActualCurvedTorusPhaseReduction ActualCurvedPhaseLocalImplicit ActualCurvedPhaseGlobalRoot
open ActualIntegerGeneralPhaseFibers
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
  AddCommGroup.toAddCommMonoid

/-- Same genuine global root controls the actual defining-function jet at every actual source. -/
theorem model_torus_regular {beta : ℂ} (L : PhaseLocalRootData beta)
    (delta : ℝ) (hG : globalBranchControl L delta)
    (epsilon : ℝ) (he : |epsilon|<delta) (m : ℤ)
    (q : Plane) (hq : q∈modelTorusHits beta epsilon m) :
    (fderiv ℝ (torusReading beta epsilon m) q).IsInvertible := by
  have hc := modelTorusHits_coordinates L delta hG epsilon he m ⟨q,hq⟩
  have hd := hG.2.2 epsilon he
  have hcount := (model_torus_finite_count L delta hG epsilon he m).2.2 q hq
  have hz : phaseLift beta epsilon (sourceClock m q)=0 := by
    rw [sourceClock,phaseLift_exp]
    exact ((torusReading_zero_iff beta epsilon m q).mp hq.2.2).resolve_left (ne_of_gt hq.2.1)
  have hpEq : fderiv ℝ (phaseLift beta epsilon) (sourceClock m q)=
      fderiv ℝ (phaseLift beta epsilon) (L.branch epsilon) := by
    dsimp only [sourceClock]
    rw [hc.1]
    simpa only [Prod.mk.eta] using phaseLift_fderiv_circle_eq beta epsilon
      (angle_m m q.1) (L.branch epsilon).1 (L.branch epsilon).2 hc.2.2
  have hp : (fderiv ℝ (phaseLift beta epsilon) (sourceClock m q)).IsInvertible := by
    rw [hpEq]
    exact hd.2.2.2.1
  exact torusReading_regular_of_phase beta epsilon m q hq.2.1 hz hp
    (sourceClock_derivative_isInvertible m q.1 hcount.1 hcount.2.2.2.2.2)

/-- Primitive actual curved model count and regularity, delta chosen before every integer. -/
theorem genuineTorusModelCountTarget_holds : genuineTorusModelCountTarget := by
  intro beta hnorm hre
  obtain ⟨L,delta,hG⟩ := actual_curved_phase_global_root beta hnorm hre
  refine ⟨delta,hG.1,?_⟩
  intro epsilon he m
  have hcount := model_torus_finite_count L delta hG epsilon he m
  refine ⟨hcount.1,hcount.2.1,?_⟩
  intro q hq
  have hc := hcount.2.2 q hq
  exact ⟨hc.2.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2.1,
    model_torus_regular L delta hG epsilon he m q hq⟩

end Poincare4D.ActualUnitCapGenuineTorusCount
#print axioms Poincare4D.ActualUnitCapGenuineTorusCount.model_torus_regular
#print axioms Poincare4D.ActualUnitCapGenuineTorusCount.genuineTorusModelCountTarget_holds
