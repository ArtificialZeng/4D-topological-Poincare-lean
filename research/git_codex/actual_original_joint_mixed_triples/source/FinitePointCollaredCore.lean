import FinitePointCollaredTarget

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalJointMixedTriples
open Set Function Filter Topology Metric
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion (IPlane JFour RelativeReplacement)
open ActualImmersionSelfPairs ActualFiniteTripleExclusion
open ActualCollaredFiniteHits (replacement_eq_outside)

/-- Constant fixed curves at the REAL finite target points supply avoidance.
Every protected source is already clear by the original opposing collar; the
same perturbation retains all self-genericity and the caller's image control. -/
theorem finitePointCollaredAvoidanceTarget_holds : finitePointCollaredAvoidanceTarget := by
  intro X _ _ _ _ g d hd K D hD hDsub hr hi ht hn ε hε hAvoid B O hB hO hdBO
  let a := min (ε/4) (1/4 : ℝ)
  have ha : 0<a := lt_min (by linarith) (by norm_num)
  have haε : a<ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ha1 : a<1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let S := closedBall (0:ℂ) 1
  let U := ball (0:ℂ) (1-a)
  letI : Fintype D := hD.fintype
  let c : D → ℝ → X := fun j _ => (j:X)
  let L : D → Set ℝ := fun _ => {0}
  have hProtected : ∀ j, ∀ z∈S\U, ∀ t∈L j, d z≠c j t := by
    intro j z hz t _ht heq
    have hhi : ‖z‖≤1 := mem_closedBall_zero_iff.mp hz.1
    have hlo : 1-a≤‖z‖ := not_lt.mp (fun h => hz.2 (mem_ball_zero_iff.mpr h))
    have habs : |‖z‖-1|<ε := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    obtain ⟨y,hy,hyj⟩ := hDsub j.property
    exact hAvoid z habs y hy (heq.trans hyj.symm)
  obtain ⟨β,hβ,hβr,hβi,hβt,hβn,_hβclean,hrel,hclear,hBO⟩ :=
    ActualFixedCurveCapAvoidance.fixedCurveCapAvoidanceTarget_holds
      X D c L d (fun _ => contMDiff_const) (fun _ => isCompact_singleton) hd
      S U ∅ B O (isCompact_closedBall _ _) isOpen_ball isCompact_empty (empty_subset _)
      hr hi ht hn (by simp) hProtected hB hO hdBO
  have hDisjoint : Disjoint (β '' S) D := by
    apply Set.disjoint_left.mpr
    rintro x hx hxD
    let j : D := ⟨x,hxD⟩
    have hxCurve : x∈c j '' L j := ⟨0,by simp [L],rfl⟩
    exact Set.disjoint_left.mp (hclear j) hx hxCurve
  refine ⟨a,ha,haε,ha1,β,hβ,hβr,hβi,hβt,hβn,hrel,?_,hDisjoint,hBO⟩
  intro z hz
  apply replacement_eq_outside hrel
  have hlo := (abs_lt.mp hz).1
  change ¬dist z 0 < 1-a
  rw [dist_zero_right]
  linarith

end Poincare4D.ActualOriginalJointMixedTriples
#print axioms Poincare4D.ActualOriginalJointMixedTriples.finitePointCollaredAvoidanceTarget_holds
