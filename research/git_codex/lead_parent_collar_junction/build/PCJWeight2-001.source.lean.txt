import PCJLocalSubstitution2

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

theorem pcj_weight_deriv2 {j : Bool} {lam : ℝ → ℝ} {δ L κ : ℝ} (hδ : 0 < δ)
    (hp : IsProfile lam δ L κ) {q : ℂ × ℂ} (hW : 0 < regDepth lam (-q.1.im) q.2) (v : ℂ × ℂ) :
    fderiv ℝ (jWeightR j lam) q v =
      -(stD (pcjConeY2 j lam q) / regDepth lam (-q.1.im) q.2) *
        (2 * jSide j * v.1.re - pcjConeY2 j lam q *
          fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v) := by
  have hWC := pcj_cda_regDepth hδ hp hW
  have hWF := (hWC.differentiableAt (by simp)).hasFDerivAt
  have hN := ((Complex.reCLM.hasFDerivAt.comp q (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt).sub_const
    (jTau j)).const_mul (2 * jSide j)
  have hI := (hasDerivAt_inv hW.ne').comp_hasFDerivAt q hWF
  have hY := hN.mul hI
  change HasFDerivAt (fun p : ℂ × ℂ => (2 * jSide j * (p.1.re - jTau j)) *
    (regDepth lam (-p.1.im) p.2)⁻¹) _ q at hY
  have hfun : (fun p : ℂ × ℂ => (2 * jSide j * (p.1.re - jTau j)) *
      (regDepth lam (-p.1.im) p.2)⁻¹) = pcjConeY2 j lam := by
    funext p
    simp only [pcjConeY2, div_eq_mul_inv]
  rw [hfun] at hY
  have hS := (hasFDerivAt_const (1 : ℝ) q).sub ((hasDerivAt_st (pcjConeY2 j lam q)).comp_hasFDerivAt q hY)
  have hev : jWeightR j lam =ᶠ[𝓝 q] (fun p => 1 - Real.smoothTransition (pcjConeY2 j lam p)) := by
    filter_upwards [hWC.continuousAt.eventually (Ioi_mem_nhds hW)] with p hp
    simp only [jWeightR, if_pos hp, pcjConeY2]
  have hd := hS.congr_of_eventuallyEq hev
  have hx := congrArg (fun A : (ℂ × ℂ) →L[ℝ] ℝ => A v) hd.fderiv
  simp [smul_eq_mul] at hx
  rw [hx]
  unfold pcjConeY2
  field_simp [hW.ne']
  <;> ring

theorem pcj_weight_deriv_bound2 {j : Bool} {lam : ℝ → ℝ} {δ L κ ρ η : ℝ} (hδ : 0 < δ)
    (hp : IsProfile lam δ L κ) {q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η) (hi : q.1.im ≤ 0)
    (v : ℂ × ℂ) : |fderiv ℝ (jWeightR j lam) q v| ≤
      (jB / regDepth lam (-q.1.im) q.2) * ((3 + L) * ‖v‖) := by
  have hW := pcj_regDepth_pos hp hq
  have hL := pcj_L_nonneg hp
  have hB := jB_nonneg
  rw [pcj_weight_deriv2 hδ hp hW]
  by_cases hd : stD (pcjConeY2 j lam q) = 0
  · simp only [hd, zero_div, neg_zero, zero_mul, abs_zero]
    positivity
  have hy := stD_support hd
  have hy0 := hy.1
  have hy1 := hy.2
  have hdv := pcj_depth_deriv_bound2 hδ hp hq hi v
  have hτ : |2 * jSide j * v.1.re| ≤ 2 * ‖v‖ := by
    calc
      _ = 2 * |v.1.re| := by rw [abs_mul, abs_mul, abs_jSide]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (abs_re_le_prod v) (by norm_num : 0 ≤ (2 : ℝ))
  have hY : |pcjConeY2 j lam q * fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v| ≤
      (1 + L) * ‖v‖ := by
    rw [abs_mul, abs_of_nonneg hy0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hy1).trans hdv
  have hn : |2 * jSide j * v.1.re - pcjConeY2 j lam q *
      fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v| ≤ (3 + L) * ‖v‖ := by
    have h := norm_sub_le (2 * jSide j * v.1.re)
      (pcjConeY2 j lam q * fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v)
    simp only [Real.norm_eq_abs] at h
    exact h.trans (by nlinarith [hτ, hY])
  rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg (stD_nonneg _) hW.le)]
  exact mul_le_mul (div_le_div_of_nonneg_right (stD_le_jB _) hW.le) hn (abs_nonneg _) (by positivity)

end Poincare4D.ParentCollarLead
