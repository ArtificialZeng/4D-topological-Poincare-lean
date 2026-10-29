import PlanarResidualCollarTargetV2

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCanonicalResidualTubes
open Set Function Metric Topology unitInterval

lemma norm_real_smul_nonneg (a : ℝ) (ha : 0≤a) (z : ℂ) : ‖a • z‖=a*‖z‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]

lemma outer_projection_fixed {outer : ℝ} (ho : 0<outer) {z : ℂ} (hz : ‖z‖≤outer) :
    outerProjection outer z=z := by
  rw [outerProjection,max_eq_left hz,div_self ho.ne',one_smul]

lemma outer_projection_norm {outer : ℝ} (ho : 0<outer) {z : ℂ} (hz : outer≤‖z‖) :
    ‖outerProjection outer z‖=outer := by
  have hn : 0<‖z‖ := ho.trans_le hz
  rw [outerProjection,max_eq_right hz,norm_real_smul_nonneg _ (div_nonneg ho.le hn.le),
    div_mul_cancel₀ _ hn.ne']

lemma outer_projection_dist {outer : ℝ} (ho : 0<outer) {z : ℂ} (hz : outer≤‖z‖) :
    dist z (outerProjection outer z)=‖z‖-outer := by
  have hn : 0<‖z‖ := ho.trans_le hz
  have hk : 0≤1-outer/‖z‖ := sub_nonneg.mpr ((div_le_one hn).mpr hz)
  have heq : z-(outer/‖z‖) • z=(1-outer/‖z‖) • z := by rw [sub_smul,one_smul]
  rw [dist_eq_norm,outerProjection,max_eq_right hz,heq,norm_real_smul_nonneg _ hk,
    sub_mul,one_mul,div_mul_cancel₀ _ hn.ne']

lemma outer_projection_continuous {outer : ℝ} (ho : 0<outer) : Continuous (outerProjection outer) := by
  unfold outerProjection
  have hc : Continuous (fun z : ℂ => outer / max outer ‖z‖) :=
    continuous_const.div (continuous_const.max continuous_norm)
      (fun z => ne_of_gt (ho.trans_le (le_max_left _ ‖z‖)))
  exact hc.smul continuous_id

variable {outer : ℝ} {ι : Type} (P : PlanarHoles outer ι)

lemma hole_projection_fixed (i : ι) {z : ℂ} (hz : P.radius i≤‖z-P.center i‖) :
    holeProjection P i z=z := by
  have hn : 0<‖z-P.center i‖ := (P.radius_pos i).trans_le hz
  rw [holeProjection,max_eq_right hz,div_self hn.ne',one_smul]
  abel

lemma hole_projection_norm (i : ι) {z : ℂ} (hne : z≠P.center i)
    (hz : ‖z-P.center i‖≤P.radius i) :
    ‖holeProjection P i z-P.center i‖=P.radius i := by
  have hn : 0<‖z-P.center i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [holeProjection,add_sub_cancel_left,max_eq_left hz,
    norm_real_smul_nonneg _ (div_nonneg (P.radius_pos i).le hn.le),div_mul_cancel₀ _ hn.ne']

lemma hole_projection_dist (i : ι) {z : ℂ} (hne : z≠P.center i)
    (hz : ‖z-P.center i‖≤P.radius i) :
    dist z (holeProjection P i z)=P.radius i-‖z-P.center i‖ := by
  have hn : 0<‖z-P.center i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hk : 0≤P.radius i/‖z-P.center i‖-1 := sub_nonneg.mpr ((one_le_div hn).mpr hz)
  have heq : P.center i+(P.radius i/‖z-P.center i‖) • (z-P.center i)-z=
      (P.radius i/‖z-P.center i‖-1) • (z-P.center i) := by
    rw [sub_smul,one_smul]
    abel
  rw [dist_comm,dist_eq_norm,holeProjection,max_eq_left hz,heq,
    norm_real_smul_nonneg _ hk,sub_mul,div_mul_cancel₀ _ hn.ne',one_mul]

lemma hole_projection_continuousOn (i : ι) :
    ContinuousOn (holeProjection P i) ({P.center i}ᶜ : Set ℂ) := by
  have hd : Continuous (fun z : ℂ => z-P.center i) := continuous_id.sub continuous_const
  have hc : ContinuousOn (fun z : ℂ => max (P.radius i) ‖z-P.center i‖ / ‖z-P.center i‖)
      ({P.center i}ᶜ : Set ℂ) :=
    ((continuous_const.max hd.norm).continuousOn).div hd.norm.continuousOn (by
      intro z hz
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))
  exact continuousOn_const.add (hc.smul hd.continuousOn)

lemma other_hole_projection_fixed {i j : ι} (hij : i≠j) {z : ℂ}
    (hz : z∈closedBall (P.center i) (P.radius i)) : holeProjection P j z=z := by
  have hNot : z∉closedBall (P.center j) (P.radius j) :=
    fun hj => Set.disjoint_left.mp (P.closed_disjoint hij) hz hj
  have hd : P.radius j<dist z (P.center j) := by
    simpa only [mem_closedBall,not_le] using hNot
  exact hole_projection_fixed P j (by simpa only [dist_eq_norm] using hd.le)

lemma outer_point_hole_fixed {z : ℂ} (hz : outer≤‖z‖) (i : ι) : holeProjection P i z=z := by
  have hNot : z∉closedBall (P.center i) (P.radius i) := by
    intro hi
    have h := P.closed_inside i hi
    have hn : ‖z‖<outer := by simpa only [mem_ball,dist_zero_right] using h
    exact (not_lt_of_ge hz) hn
  have hd : P.radius i<dist z (P.center i) := by
    simpa only [mem_closedBall,not_le] using hNot
  exact hole_projection_fixed P i (by simpa only [dist_eq_norm] using hd.le)

end Poincare4D.ActualCanonicalResidualTubes
#print axioms Poincare4D.ActualCanonicalResidualTubes.outer_projection_dist
#print axioms Poincare4D.ActualCanonicalResidualTubes.hole_projection_dist
