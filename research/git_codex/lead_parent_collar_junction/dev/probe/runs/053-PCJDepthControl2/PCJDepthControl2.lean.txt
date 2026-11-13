import PCJJointTaylor2

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

/-- The unmodelled depth derivative is exactly a normal-disk profile contribution. -/
theorem pcj_depth_remainder2 {lam : ℝ → ℝ} {δ L κ : ℝ} (hδ : 0 < δ)
    (hp : IsProfile lam δ L κ) {q : ℂ × ℂ} (hW : 0 < regDepth lam (-q.1.im) q.2)
    (v : ℂ × ℂ) :
    |fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v +
      pcjDepthT2 lam q * v.1.im| ≤ L * ‖v‖ := by
  have ht := pcj_lam_ratio hp hW
  have hN := pcj_norm_fderiv_profile hp q
  have hop : |fderiv ℝ (fun p : ℂ × ℂ => lam ‖p.2‖) q v| ≤
      ‖fderiv ℝ (fun p : ℂ × ℂ => lam ‖p.2‖) q‖ * ‖v‖ := by
    simpa only [Real.norm_eq_abs] using
      (fderiv ℝ (fun p : ℂ × ℂ => lam ‖p.2‖) q).le_opNorm v
  rw [pcj_fderiv_depth hδ hp hW]
  rw [show (q.1.im * v.1.im + lam ‖q.2‖ * fderiv ℝ (fun p : ℂ × ℂ => lam ‖p.2‖) q v) /
      regDepth lam (-q.1.im) q.2 + pcjDepthT2 lam q * v.1.im =
      (lam ‖q.2‖ / regDepth lam (-q.1.im) q.2) *
        fderiv ℝ (fun p : ℂ × ℂ => lam ‖p.2‖) q v by unfold pcjDepthT2; ring]
  rw [abs_mul, abs_of_nonneg ht.1]
  calc
    _ ≤ |fderiv ℝ (fun p : ℂ × ℂ => lam ‖p.2‖) q v| :=
      mul_le_of_le_one_left (abs_nonneg _) ht.2
    _ ≤ _ := hop.trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _))

theorem pcj_depth_deriv_bound2 {lam : ℝ → ℝ} {δ L κ ρ η : ℝ} {j : Bool} (hδ : 0 < δ)
    (hp : IsProfile lam δ L κ) {q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η) (hi : q.1.im ≤ 0)
    (v : ℂ × ℂ) :
    |fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v| ≤ (1 + L) * ‖v‖ := by
  have hr := pcj_depth_remainder2 hδ hp (pcj_regDepth_pos hp hq) v
  have ht : 0 ≤ pcjDepthT2 lam q ∧ pcjDepthT2 lam q ≤ 1 := pcj_depth_ratio hp hq hi
  have hT : |pcjDepthT2 lam q * v.1.im| ≤ ‖v‖ := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (abs_im_le_prod v)
  calc
    _ = |(fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v +
        pcjDepthT2 lam q * v.1.im) + -(pcjDepthT2 lam q * v.1.im)| := by congr 1; ring
    _ ≤ |fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v + pcjDepthT2 lam q * v.1.im| +
        |-(pcjDepthT2 lam q * v.1.im)| := abs_add_le _ _
    _ ≤ L * ‖v‖ + ‖v‖ := add_le_add hr (by simpa only [abs_neg] using hT)
    _ = _ := by ring

def pcjProfileLift2 (lam : ℝ → ℝ) (q : ℂ × ℂ) : (ℂ × ℂ) × ℝ :=
  (q, regDepth lam (-q.1.im) q.2)

theorem pcj_lift_deriv_bound2 {lam : ℝ → ℝ} {δ L κ ρ η : ℝ} {j : Bool} (hδ : 0 < δ)
    (hp : IsProfile lam δ L κ) {q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η) (hi : q.1.im ≤ 0)
    (v : ℂ × ℂ) : ‖fderiv ℝ (pcjProfileLift2 lam) q v‖ ≤ (1 + L) * ‖v‖ := by
  have hW := ((pcj_cda_regDepth hδ hp (pcj_regDepth_pos hp hq)).differentiableAt (by simp)).hasFDerivAt
  have hP := (hasFDerivAt_id (𝕜 := ℝ) q).prodMk hW
  change HasFDerivAt (pcjProfileLift2 lam) _ q at hP
  rw [hP.fderiv]
  change max ‖v‖ ‖fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v‖ ≤ _
  rw [Real.norm_eq_abs]
  apply max_le
  · have hL := pcj_L_nonneg hp
    nlinarith [norm_nonneg v]
  · exact pcj_depth_deriv_bound2 hδ hp hq hi v

end Poincare4D.ParentCollarLead
