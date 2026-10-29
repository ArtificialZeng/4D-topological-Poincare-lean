import PlanarRadialGeometryCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCanonicalResidualTubes
open Set Function Metric Topology unitInterval

def planarLine (t : ℝ) (z y : ℂ) : ℂ := (1-t) • z+t • y

lemma planar_line_fixed (t : ℝ) (z : ℂ) : planarLine t z z=z := by
  unfold planarLine
  rw [←add_smul]
  simp

lemma outer_line_norm {outer : ℝ} (ho : 0<outer) {z : ℂ} (hz : outer≤‖z‖)
    {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) :
    ‖planarLine t z (outerProjection outer z)‖=(1-t)*‖z‖+t*outer := by
  have hn : 0<‖z‖ := ho.trans_le hz
  have hk : 0≤(1-t)+t*(outer/‖z‖) :=
    add_nonneg (sub_nonneg.mpr ht1) (mul_nonneg ht0 (div_nonneg ho.le hn.le))
  unfold planarLine outerProjection
  rw [max_eq_right hz,smul_smul,←add_smul,norm_real_smul_nonneg _ hk,
    add_mul,mul_assoc,div_mul_cancel₀ _ hn.ne']

variable {outer : ℝ} {ι : Type} (P : PlanarHoles outer ι)

lemma hole_line_norm (i : ι) {z : ℂ} (hne : z≠P.center i)
    (hz : ‖z-P.center i‖≤P.radius i) {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) :
    ‖planarLine t z (holeProjection P i z)-P.center i‖=
      (1-t)*‖z-P.center i‖+t*P.radius i := by
  have hn : 0<‖z-P.center i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hk : 0≤(1-t)+t*(P.radius i/‖z-P.center i‖) :=
    add_nonneg (sub_nonneg.mpr ht1) (mul_nonneg ht0 (div_nonneg (P.radius_pos i).le hn.le))
  have heq : planarLine t z (holeProjection P i z)-P.center i=
      ((1-t)+t*(P.radius i/‖z-P.center i‖)) • (z-P.center i) := by
    unfold planarLine holeProjection
    rw [max_eq_left hz]
    module
  rw [heq,norm_real_smul_nonneg _ hk,add_mul,mul_assoc,div_mul_cancel₀ _ hn.ne']

lemma radial_line_in_collar {delta : ℝ} (hdpos : 0<delta) (hd : ∀ i,delta<P.radius i)
    {z : ℂ} (hz : z∈planarCollar P delta) {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) :
    planarLine t z (radialRetractionV2 P z)∈planarCollar P delta := by
  obtain ho|⟨i,hi⟩|hr := radial_cases P z
  · rw [radial_outer P ho]
    have hnorm := outer_line_norm P.outer_pos ho ht0 ht1
    have hlo : outer≤‖planarLine t z (outerProjection outer z)‖ := by
      rw [hnorm]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr ho)]
    have hhi : ‖planarLine t z (outerProjection outer z)‖≤‖z‖ := by
      rw [hnorm]
      nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ho)]
    apply (collar_mem_iff P delta _).mpr
    refine ⟨hhi.trans_lt ((collar_mem_iff P delta z).mp hz).1,?_⟩
    intro j
    have hnot : planarLine t z (outerProjection outer z)∉closedBall (P.center j) (P.radius j) := by
      intro hj
      have hinside := P.closed_inside j hj
      have hlt : ‖planarLine t z (outerProjection outer z)‖<outer := by
        simpa only [mem_ball,dist_zero_right] using hinside
      exact (not_lt_of_ge hlo) hlt
    have hj : P.radius j<‖planarLine t z (outerProjection outer z)-P.center j‖ := by
      simpa only [mem_closedBall,dist_eq_norm,not_le] using hnot
    linarith
  · have hclosed := ball_subset_closedBall hi
    have hnorm : ‖z-P.center i‖≤P.radius i := by
      simpa only [mem_closedBall,dist_eq_norm] using hclosed
    have hne := collar_ne_centers P hd hz i
    rw [radial_hole P i hclosed]
    have hline := hole_line_norm P i hne hnorm ht0 ht1
    have hlo : ‖z-P.center i‖≤‖planarLine t z (holeProjection P i z)-P.center i‖ := by
      rw [hline]
      nlinarith [mul_nonneg ht0 (sub_nonneg.mpr hnorm)]
    have hhi : ‖planarLine t z (holeProjection P i z)-P.center i‖≤P.radius i := by
      rw [hline]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hnorm)]
    have hfoot : planarLine t z (holeProjection P i z)∈closedBall (P.center i) (P.radius i) := by
      simpa only [mem_closedBall,dist_eq_norm] using hhi
    have houter : ‖planarLine t z (holeProjection P i z)‖<outer := by
      simpa only [mem_ball,dist_zero_right] using P.closed_inside i hfoot
    apply (collar_mem_iff P delta _).mpr
    constructor
    · linarith
    · intro j
      by_cases hij : i=j
      · subst j
        exact (((collar_mem_iff P delta z).mp hz).2 i).trans_le hlo
      · have hnot : planarLine t z (holeProjection P i z)∉closedBall (P.center j) (P.radius j) :=
          fun hj => Set.disjoint_left.mp (P.closed_disjoint hij) hfoot hj
        have hj : P.radius j<‖planarLine t z (holeProjection P i z)-P.center j‖ := by
          simpa only [mem_closedBall,dist_eq_norm,not_le] using hnot
        linarith
  · rw [radial_residual_fixed P hr,planar_line_fixed]
    exact hz

end Poincare4D.ActualCanonicalResidualTubes
#print axioms Poincare4D.ActualCanonicalResidualTubes.radial_line_in_collar
