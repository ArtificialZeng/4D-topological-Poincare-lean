import RoundLensImageTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
namespace Poincare4D.ActualRoundLensImageTransport
open WholeWhitneyCollar ActualRoundLensSource ActualRoundMixedTransport
open ManifoldRelativeImmersion ActualCollarImmersionBridge

/-- Boundary detection uses the proved interior equivalence on the whole
closed disk, including both corners. No smoothness of the clock is needed. -/
theorem roundLensFormula_frontier_iff (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 1) :
    z ∈ sphere (0:ℂ) 1 ↔ roundLensFormula z ∈ frontier lens := by
  rw [frontier, isCompact_lens.isClosed.closure_eq, mem_sdiff]
  constructor
  · intro hzs
    refine ⟨roundLensFormula_mem_lens z hz, ?_⟩
    intro hi
    have hb := (roundLensFormula_interior_iff z hz).mpr hi
    have he : ‖z‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hzs
    have hl := mem_ball_zero_iff.mp hb
    exact (ne_of_lt hl) he
  · rintro ⟨_, hni⟩
    have hn : ¬ ‖z‖ < 1 := by
      intro h
      exact hni ((roundLensFormula_interior_iff z hz).mp (mem_ball_zero_iff.mpr h))
    have he : ‖z‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hz) (le_of_not_gt hn)
    simpa only [Metric.mem_sphere, dist_zero_right] using he

/-- Entire image, not only a one-sided boundary inclusion. -/
theorem roundLensFormula_image_sphere :
    roundLensFormula '' sphere (0:ℂ) 1 = frontier lens := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (roundLensFormula_frontier_iff z (sphere_subset_closedBall hz)).mp hz
  · intro hp
    obtain ⟨z,hz,hzp⟩ := roundLensFormula_surj p (isCompact_lens.isClosed.frontier_subset hp)
    exact ⟨z, (roundLensFormula_frontier_iff z hz).mpr (hzp.symm ▸ hp), hzp⟩

/-- Entire open-disk image from the existing actual closed-disk surjection. -/
theorem roundLensFormula_image_ball :
    roundLensFormula '' ball (0:ℂ) 1 = interior lens := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (roundLensFormula_interior_iff z (ball_subset_closedBall hz)).mp hz
  · intro hp
    obtain ⟨z,hz,hzp⟩ := roundLensFormula_surj p (interior_subset hp)
    exact ⟨z, (roundLensFormula_interior_iff z hz).mpr (hzp.symm ▸ hp), hzp⟩

/-- Transport the exact formula image through the original coordinate
equivalence and arbitrary same beta, with no injectivity requirement. -/
theorem roundDiskMap_image_of_formula_image
    {X : Type} (β : ℂ → X) (α : ℂ → WholeWhitneyCollar.Plane)
    (hα : EqOn α roundLensFormula (closedBall (0:ℂ) 1))
    (S : Set ℂ) (L : Set WholeWhitneyCollar.Plane)
    (hS : S ⊆ closedBall (0:ℂ) 1) (hL : roundLensFormula '' S = L) :
    roundDiskMap β α '' S = β '' (planeCoordinates ⁻¹' L) := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨planeCoordinates.symm (α z), ?_, rfl⟩
    change planeCoordinates (planeCoordinates.symm (α z)) ∈ L
    rw [planeCoordinates.apply_symm_apply, hα (hS hz), ← hL]
    exact mem_image_of_mem roundLensFormula hz
  · rintro ⟨w,hw,rfl⟩
    have hr : planeCoordinates w ∈ roundLensFormula '' S := hL.symm ▸ hw
    obtain ⟨z,hz,hzw⟩ := hr
    refine ⟨z,hz,?_⟩
    change β (planeCoordinates.symm (α z)) = β w
    rw [hα (hS hz), hzw, planeCoordinates.symm_apply_apply]

end Poincare4D.ActualRoundLensImageTransport
#print axioms Poincare4D.ActualRoundLensImageTransport.roundLensFormula_image_sphere
#print axioms Poincare4D.ActualRoundLensImageTransport.roundLensFormula_image_ball
