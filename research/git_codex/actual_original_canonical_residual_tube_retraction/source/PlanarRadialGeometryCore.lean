import PlanarRadialAlgebraCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCanonicalResidualTubes
open Set Function Metric Topology unitInterval
variable {outer : ℝ} {ι : Type} (P : PlanarHoles outer ι)

lemma residual_mem_iff (z : ℂ) : z∈planarResidual P ↔
    ‖z‖≤outer ∧ ∀ i,P.radius i≤‖z-P.center i‖ := by
  simp only [planarResidual,mem_sdiff,mem_closedBall,mem_iUnion,
    mem_ball,dist_eq_norm,sub_zero,not_exists,not_lt]

lemma collar_mem_iff (delta : ℝ) (z : ℂ) : z∈planarCollar P delta ↔
    ‖z‖<outer+delta ∧ ∀ i,P.radius i-delta<‖z-P.center i‖ := by
  simp only [planarCollar,mem_sdiff,mem_ball,mem_iUnion,
    mem_closedBall,dist_eq_norm,sub_zero,not_exists,not_le]

lemma residual_compact : IsCompact (planarResidual P) :=
  (isCompact_closedBall (0:ℂ) outer).diff (isOpen_iUnion (fun _ => isOpen_ball))

lemma collar_open (delta : ℝ) : IsOpen (planarCollar P delta) := by
  let : Finite ι := P.finite_index
  exact isOpen_ball.sdiff (isClosed_iUnion_of_finite (fun _ => isClosed_closedBall))

lemma residual_in_collar {delta : ℝ} (hd : 0<delta) :
    planarResidual P⊆planarCollar P delta := by
  intro z hz
  obtain ⟨ho,hi⟩ := (residual_mem_iff P z).mp hz
  apply (collar_mem_iff P delta z).mpr
  constructor
  · linarith
  · intro i
    have h := hi i
    linarith

lemma collar_ne_centers {delta : ℝ} (hd : ∀ i,delta<P.radius i)
    {z : ℂ} (hz : z∈planarCollar P delta) (i : ι) : z≠P.center i := by
  have h := ((collar_mem_iff P delta z).mp hz).2 i
  intro heq
  rw [heq,sub_self,norm_zero] at h
  have hi := hd i
  linarith

lemma radial_residual_fixed {z : ℂ} (hz : z∈planarResidual P) : radialRetractionV2 P z=z := by
  classical
  obtain ⟨ho,hi⟩ := (residual_mem_iff P z).mp hz
  simp only [radialRetractionV2,outer_projection_fixed P.outer_pos ho,hole_projection_fixed P _ (hi _),sub_self,
    Finset.sum_const_zero,add_zero]

lemma radial_outer {z : ℂ} (hz : outer≤‖z‖) :
    radialRetractionV2 P z=outerProjection outer z := by
  classical
  simp only [radialRetractionV2,outer_point_hole_fixed P hz,sub_self,Finset.sum_const_zero,add_zero]

lemma radial_hole (i : ι) {z : ℂ} (hz : z∈closedBall (P.center i) (P.radius i)) :
    radialRetractionV2 P z=holeProjection P i z := by
  classical
  have ho : ‖z‖≤outer := by
    have h := P.closed_inside i hz
    exact (by simpa only [mem_ball,dist_zero_right] using h : ‖z‖<outer).le
  unfold radialRetractionV2
  dsimp only
  rw [outer_projection_fixed P.outer_pos ho]
  rw [Finset.sum_eq_single i]
  · abel
  · intro j _ hji
    rw [other_hole_projection_fixed P hji.symm hz,sub_self]
  · simp

lemma outer_circle_residual {z : ℂ} (hz : ‖z‖=outer) : z∈planarResidual P := by
  apply (residual_mem_iff P z).mpr
  refine ⟨hz.le,fun i => ?_⟩
  have hn : z∉closedBall (P.center i) (P.radius i) := by
    intro hi
    have h := P.closed_inside i hi
    have hlt : ‖z‖<outer := by simpa only [mem_ball,dist_zero_right] using h
    exact (not_lt_of_ge hz.ge) hlt
  have hlt : P.radius i<‖z-P.center i‖ := by
    simpa only [mem_closedBall,dist_eq_norm,not_le] using hn
  exact hlt.le

lemma hole_circle_residual (i : ι) {z : ℂ} (hz : ‖z-P.center i‖=P.radius i) :
    z∈planarResidual P := by
  have hi : z∈closedBall (P.center i) (P.radius i) := by
    simpa only [mem_closedBall,dist_eq_norm] using hz.le
  apply (residual_mem_iff P z).mpr
  constructor
  · exact (by simpa only [mem_ball,dist_zero_right] using P.closed_inside i hi : ‖z‖<outer).le
  · intro j
    by_cases h : i=j
    · simpa only [←h] using hz.ge
    · have hnot : z∉closedBall (P.center j) (P.radius j) :=
        fun hj => Set.disjoint_left.mp (P.closed_disjoint h) hi hj
      exact (by simpa only [mem_closedBall,dist_eq_norm,not_le] using hnot :
        P.radius j<‖z-P.center j‖).le

lemma radial_cases (z : ℂ) : outer≤‖z‖ ∨
    (∃ i,z∈ball (P.center i) (P.radius i)) ∨ z∈planarResidual P := by
  by_cases ho : outer≤‖z‖
  · exact Or.inl ho
  · by_cases hh : ∃ i,z∈ball (P.center i) (P.radius i)
    · exact Or.inr (Or.inl hh)
    · refine Or.inr (Or.inr ((residual_mem_iff P z).mpr ⟨le_of_not_ge ho,?_⟩))
      intro i
      have hn : z∉ball (P.center i) (P.radius i) := fun hi => hh ⟨i,hi⟩
      simpa only [mem_ball,dist_eq_norm,not_lt] using hn

lemma radial_range_distance {delta : ℝ} (hpos : 0<delta) (hd : ∀ i,delta<P.radius i)
    {z : ℂ} (hz : z∈planarCollar P delta) :
    radialRetractionV2 P z∈planarResidual P ∧ dist z (radialRetractionV2 P z)<delta := by
  obtain ho|⟨i,hi⟩|hr := radial_cases P z
  · rw [radial_outer P ho]
    constructor
    · exact outer_circle_residual P (outer_projection_norm P.outer_pos ho)
    · rw [outer_projection_dist P.outer_pos ho]
      have h := ((collar_mem_iff P delta z).mp hz).1
      linarith
  · have hclosed := ball_subset_closedBall hi
    have hnorm : ‖z-P.center i‖≤P.radius i := by
      simpa only [mem_closedBall,dist_eq_norm] using hclosed
    have hne := collar_ne_centers P hd hz i
    rw [radial_hole P i hclosed]
    constructor
    · exact hole_circle_residual P i (hole_projection_norm P i hne hnorm)
    · rw [hole_projection_dist P i hne hnorm]
      have h := ((collar_mem_iff P delta z).mp hz).2 i
      linarith
  · rw [radial_residual_fixed P hr]
    exact ⟨hr,by simpa only [dist_self] using hpos⟩

end Poincare4D.ActualCanonicalResidualTubes
#print axioms Poincare4D.ActualCanonicalResidualTubes.radial_range_distance
