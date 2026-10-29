import CrossContinuityCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualNativeCellCollapse
open Set Function Metric Topology unitInterval

lemma cross_homotopy_zero (p : ℂ × ℂ) : crossHomotopy (0,p)=p := by simp [crossHomotopy]
lemma cross_homotopy_one (p : ℂ × ℂ) : crossHomotopy (1,p)=crossRetraction p := by simp [crossHomotopy]

lemma cross_homotopy_fixed (t : ℝ) {p : ℂ × ℂ} (hp : p∈coreAxes) : crossHomotopy (t,p)=p := by
  unfold crossHomotopy
  rw [cross_fixed hp]
  module

lemma cross_left_homotopy (t : ℝ) {p : ℂ × ℂ} (hp : 2*‖p.2‖≤‖p.1‖) :
    crossHomotopy (t,p)=(p.1,(1-t) • p.2) := by
  unfold crossHomotopy
  rw [cross_left_retraction hp]
  apply Prod.ext
  · change (1-t) • p.1+t • p.1=p.1
    rw [← add_smul]
    simp
  · change (1-t) • p.2+t • (0:ℂ)=(1-t) • p.2
    simp

lemma cross_right_homotopy (t : ℝ) {p : ℂ × ℂ} (hp : 2*‖p.1‖≤‖p.2‖) :
    crossHomotopy (t,p)=((1-t) • p.1,p.2) := by
  unfold crossHomotopy
  rw [cross_right_retraction hp]
  apply Prod.ext
  · change (1-t) • p.1+t • (0:ℂ)=(1-t) • p.1
    simp
  · change (1-t) • p.2+t • p.2=p.2
    rw [← add_smul]
    simp

lemma real_smul_norm (a : ℝ) (ha : 0≤a) (z : ℂ) : ‖a • z‖=a*‖z‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]

lemma cross_homotopy_norm (t : I) (p : ℂ × ℂ) :
    ‖(crossHomotopy ((t:ℝ),p)).1‖≤‖p.1‖ ∧ ‖(crossHomotopy ((t:ℝ),p)).2‖≤‖p.2‖ := by
  have ht0 := t.property.1
  have ht1 := t.property.2
  have hc : 0≤1-(t:ℝ) := sub_nonneg.mpr ht1
  constructor
  · change ‖(1-(t:ℝ)) • p.1+(t:ℝ) • (crossRetraction p).1‖≤‖p.1‖
    calc
      _ ≤ ‖(1-(t:ℝ)) • p.1‖+‖(t:ℝ) • (crossRetraction p).1‖ := norm_add_le _ _
      _ = (1-(t:ℝ))*‖p.1‖+(t:ℝ)*‖(crossRetraction p).1‖ := by rw [real_smul_norm _ hc,real_smul_norm _ ht0]
      _ ≤ ‖p.1‖ := by nlinarith [mul_le_mul_of_nonneg_left (cross_norm_decreases p).1 ht0]
  · change ‖(1-(t:ℝ)) • p.2+(t:ℝ) • (crossRetraction p).2‖≤‖p.2‖
    calc
      _ ≤ ‖(1-(t:ℝ)) • p.2‖+‖(t:ℝ) • (crossRetraction p).2‖ := norm_add_le _ _
      _ = (1-(t:ℝ))*‖p.2‖+(t:ℝ)*‖(crossRetraction p).2‖ := by rw [real_smul_norm _ hc,real_smul_norm _ ht0]
      _ ≤ ‖p.2‖ := by nlinarith [mul_le_mul_of_nonneg_left (cross_norm_decreases p).2 ht0]

lemma cross_homotopy_closed (rho : ℝ) : MapsTo crossHomotopy
    (Icc (0:ℝ) 1 ×ˢ ActualDoublePointPlumbing.closedPolydisk rho)
    (ActualDoublePointPlumbing.closedPolydisk rho) := by
  rintro ⟨t,p⟩ ⟨ht,hp⟩
  have h := cross_homotopy_norm ⟨t,ht⟩ p
  constructor
  · exact mem_closedBall.mpr (by simpa only [dist_zero_right] using h.1.trans (by simpa only [mem_closedBall,dist_zero_right] using hp.1))
  · exact mem_closedBall.mpr (by simpa only [dist_zero_right] using h.2.trans (by simpa only [mem_closedBall,dist_zero_right] using hp.2))

lemma cross_homotopy_open (rho : ℝ) : MapsTo crossHomotopy
    (Icc (0:ℝ) 1 ×ˢ ActualOriginalOpenNeighborhood.openPolydisk rho)
    (ActualOriginalOpenNeighborhood.openPolydisk rho) := by
  rintro ⟨t,p⟩ ⟨ht,hp⟩
  have h := cross_homotopy_norm ⟨t,ht⟩ p
  constructor
  · exact mem_ball.mpr (by simpa only [dist_zero_right] using h.1.trans_lt (by simpa only [mem_ball,dist_zero_right] using hp.1))
  · exact mem_ball.mpr (by simpa only [dist_zero_right] using h.2.trans_lt (by simpa only [mem_ball,dist_zero_right] using hp.2))

end Poincare4D.ActualNativeCellCollapse
#print axioms Poincare4D.ActualNativeCellCollapse.cross_homotopy_closed
