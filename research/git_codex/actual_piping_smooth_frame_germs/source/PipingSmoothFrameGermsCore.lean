import PipingSmoothFrameClamp
import PipingSmoothPositiveFramePathCore

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped ContDiff Matrix.Norms.Elementwise

namespace Poincare4D.ActualPipingSmoothFrameGerms
open ActualPipingSmoothPositiveFramePath

/-- Actual same-component endpoint matrices are connected using the proved
positive determinant path, with exact exterior plateaus. -/
theorem smooth_fixed_matrix_bridge (A₀ A₁ : NormalMatrix)
    (h : 0 < A₀.det * A₁.det) :
    ∃ H : ℝ → NormalMatrix, ContDiff ℝ ∞ H ∧
      (∀ t, (H t).det ≠ 0) ∧
      EqOn H (fun _ => A₀) (Iic (1/3)) ∧
      EqOn H (fun _ => A₁) (Ici (2/3)) := by
  have h₀ : A₀.det ≠ 0 := (mul_ne_zero_iff.mp h.ne').1
  have h₁ : A₁.det ≠ 0 := (mul_ne_zero_iff.mp h.ne').2
  have hD : 0 < (A₀⁻¹*A₁).det := by
    rw [Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,inv_mul_eq_div]
    rcases mul_pos_iff.mp h with hh | hh
    · exact div_pos hh.2 hh.1
    · exact div_pos_of_neg_of_neg hh.2 hh.1
  obtain ⟨K,hK,hKdet,hKl,hKr⟩ := pipingSmoothPositiveFramePathTarget_holds (A₀⁻¹*A₁) hD
  let H : ℝ → NormalMatrix := fun t => A₀ * K (3*t-1)
  have hs : ContDiff ℝ ∞ H := contDiff_normalMatrix_mul contDiff_const
    (hK.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  refine ⟨H,hs,?_,?_,?_⟩
  · intro t
    simpa only [H,Matrix.det_mul] using mul_ne_zero h₀ (hKdet (3*t-1)).ne'
  · intro t ht
    have hk := hKl (show 3*t-1 ∈ Iic (0:ℝ) by change t ≤ 1/3 at ht; change 3*t-1 ≤ 0; linarith)
    simp only [H,hk,Matrix.mul_one]
  · intro t ht
    have hk := hKr (show 3*t-1 ∈ Ici (1:ℝ) by change 2/3 ≤ t at ht; change 1 ≤ 3*t-1; linarith)
    change A₀ * K (3*t-1) = A₁
    rw [hk,Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr h₀)]

/-- Global smooth endpoint-compatible normal blocks, constructed from the
actual local blocks with no assumed completed path or global extension. -/
theorem pipingSmoothFrameGermsTarget_holds : pipingSmoothFrameGermsTarget := by
  intro B₀ B₁ ε₀ ε₁ hε₀ hε₁ hB₀ hB₁ hd₀ hd₁ hsign
  obtain ⟨σ₀,d₀,hd₀pos,hd₀ε,hd₀8,hs₀,hm₀,he₀,hc₀⟩ := smooth_center_clamp 0 ε₀ hε₀
  obtain ⟨σ₁,d₁,hd₁pos,hd₁ε,hd₁8,hs₁,hm₁,he₁,hc₁⟩ := smooth_center_clamp 1 ε₁ hε₁
  let A₀ := B₀ 0
  let A₁ := B₁ 1
  have hn₀ : A₀.det ≠ 0 := hd₀ 0 (by simpa using hε₀)
  have hn₁ : A₁.det ≠ 0 := hd₁ 1 (by simpa using hε₁)
  have hu₀ : IsUnit A₀.det := isUnit_iff_ne_zero.mpr hn₀
  have hu₁ : IsUnit A₁.det := isUnit_iff_ne_zero.mpr hn₁
  have hi₀ : A₀⁻¹.det ≠ 0 := isUnit_iff_ne_zero.mp (A₀.isUnit_nonsing_inv_det hu₀)
  have hi₁ : A₁⁻¹.det ≠ 0 := isUnit_iff_ne_zero.mp (A₁.isUnit_nonsing_inv_det hu₁)
  obtain ⟨H,hH,hHdet,hHl,hHr⟩ := smooth_fixed_matrix_bridge A₀ A₁ hsign
  let L := B₀ ∘ σ₀
  let R := B₁ ∘ σ₁
  have hL : ContDiff ℝ ∞ L := hB₀.comp_contDiff hs₀ hm₀
  have hR : ContDiff ℝ ∞ R := hB₁.comp_contDiff hs₁ hm₁
  let B : ℝ → NormalMatrix := fun t => L t * A₀⁻¹ * H t * A₁⁻¹ * R t
  have hBs : ContDiff ℝ ∞ B := contDiff_normalMatrix_mul
    (contDiff_normalMatrix_mul
      (contDiff_normalMatrix_mul (contDiff_normalMatrix_mul hL contDiff_const) hH)
      contDiff_const) hR
  let δ := min d₀ d₁
  have hδ : 0 < δ := lt_min hd₀pos hd₁pos
  have hδ₀ : δ ≤ d₀ := min_le_left _ _
  have hδ₁ : δ ≤ d₁ := min_le_right _ _
  refine ⟨B,δ,hδ,lt_of_le_of_lt hδ₀ hd₀ε,lt_of_le_of_lt hδ₁ hd₁ε,
    lt_of_le_of_lt hδ₀ hd₀8,hBs,?_,?_,?_⟩
  · intro t
    have hld : (L t).det ≠ 0 := hd₀ (σ₀ t) (hm₀ t)
    have hrd : (R t).det ≠ 0 := hd₁ (σ₁ t) (hm₁ t)
    simpa only [B,Matrix.det_mul] using
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hld hi₀) (hHdet t)) hi₁) hrd
  · intro t ht
    have ht₀ : t ∈ ball (0:ℝ) d₀ := ball_subset_ball hδ₀ ht
    have hleft : t < 1/8 := by
      rw [Real.ball_eq_Ioo] at ht₀
      linarith [ht₀.2]
    have hs : σ₀ t = t := he₀ ht₀
    have hdist : 2*d₁ ≤ dist t (1:ℝ) := by
      rw [Real.dist_eq,abs_of_nonpos (by linarith : t-1 ≤ 0)]
      linarith
    have hr : R t = A₁ := congrArg B₁ (hc₁ t hdist)
    have hh : H t = A₀ := hHl (by change t ≤ 1/3; linarith)
    change L t * A₀⁻¹ * H t * A₁⁻¹ * R t = B₀ t
    rw [hh,hr,Matrix.nonsing_inv_mul_cancel_right _ _ hu₀,
      Matrix.nonsing_inv_mul_cancel_right _ _ hu₁]
    exact congrArg B₀ hs
  · intro t ht
    have ht₁ : t ∈ ball (1:ℝ) d₁ := ball_subset_ball hδ₁ ht
    have hright : 7/8 < t := by
      rw [Real.ball_eq_Ioo] at ht₁
      linarith [ht₁.1]
    have hs : σ₁ t = t := he₁ ht₁
    have hdist : 2*d₀ ≤ dist t (0:ℝ) := by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (by linarith : 0 ≤ t)]
      linarith
    have hl : L t = A₀ := congrArg B₀ (hc₀ t hdist)
    have hh : H t = A₁ := hHr (by change 2/3 ≤ t; linarith)
    change L t * A₀⁻¹ * H t * A₁⁻¹ * R t = B₁ t
    rw [hl,hh,Matrix.mul_nonsing_inv _ hu₀,Matrix.one_mul,
      Matrix.mul_nonsing_inv _ hu₁,Matrix.one_mul]
    exact congrArg B₁ hs

end Poincare4D.ActualPipingSmoothFrameGerms

#print axioms Poincare4D.ActualPipingSmoothFrameGerms.smooth_fixed_matrix_bridge
#print axioms Poincare4D.ActualPipingSmoothFrameGerms.pipingSmoothFrameGermsTarget_holds
