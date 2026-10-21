import ActualQuarterBandSigns

/-! Both directions for the original band parameters and the literal half-band lift. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPuncturedTorusQuadrant
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.BingShrinking.Whitehead

theorem band_positive_has_lift (c : Bool) {p : ℝ × ℂ} (hp : p ∈ Bpar)
    (hq : bandPt c p ∈ quadrant false false) :
    ∃ w ∈ bandHalf, bandChart c p = π w := by
  obtain ⟨hs, hi⟩ := (bandPt_quadrant_iff c hp).mp hq
  let w : ℂ := ((bandX p.1 : ℝ) : ℂ) + ((-(Complex.arg (bconj c p.2)) / (2 * Real.pi) : ℝ) : ℂ) * I
  refine ⟨w, ?_, bandChart_eq_π c p⟩
  have hx := bandX_mem_Icc hp.1 hp.2.1
  have ha0 : 0 ≤ Complex.arg (bconj c p.2) := Complex.arg_nonneg_iff.mpr hi
  have hap := Complex.arg_le_pi (bconj c p.2)
  have hpi : 0 < 2 * Real.pi := by positivity
  change 1 / 4 ≤ w.re ∧ w.re ≤ 1 / 2 ∧ -(1 / 2) ≤ w.im ∧ w.im ≤ 0
  dsimp [w]
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, add_zero, zero_add]
  refine ⟨hx.1, bandX_le_half_iff.mpr hs, ?_, ?_⟩
  · rw [le_div_iff₀ hpi]; nlinarith
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpi.le

theorem band_lift_has_positive_point (c : Bool) {w : ℂ} (hw : w ∈ bandHalf) :
    ∃ p ∈ Bpar, bandPt c p ∈ quadrant false false ∧ bandChart c p = π w := by
  let θ : ℝ := -(2 * Real.pi * w.im)
  let ζ : ℂ := bconj c (((2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I))
  let p : ℝ × ℂ := (bandXinv w.re, ζ)
  have hθ0 : 0 ≤ θ := by dsimp [θ]; nlinarith [Real.pi_pos, hw.2.2.2]
  have hθp : θ ≤ Real.pi := by dsimp [θ]; nlinarith [Real.pi_pos, hw.2.2.1]
  have hn : ‖ζ‖ = 2 := by
    dsimp [ζ]
    rw [norm_bconj, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    norm_num
  have hp : p ∈ Bpar := by
    change sI ≤ bandXinv w.re ∧ bandXinv w.re ≤ sIII ∧ ‖ζ‖ = 2
    refine ⟨?_, ?_, hn⟩ <;> unfold bandXinv <;> nlinarith [sI_lt_sIII, hw.1, hw.2.1]
  refine ⟨p, hp, ?_, ?_⟩
  · apply (bandPt_quadrant_iff c hp).mpr
    constructor
    · apply bandX_le_half_iff.mp
      change bandX (bandXinv w.re) ≤ 1 / 2
      rw [bandX_bandXinv]
      exact hw.2.1
    · change 0 ≤ (bconj c ζ).im
      dsimp [ζ]
      rw [bconj_bconj, Complex.exp_mul_I]
      simp only [Complex.mul_im, Complex.add_im, Complex.I_re, Complex.I_im,
        Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
      have hs := Real.sin_nonneg_of_mem_Icc ⟨hθ0, hθp⟩
      norm_num at *
      positivity
  · change bandChart c (bandXinv w.re, ζ) = π w
    simp only [bandChart, bandX_bandXinv, ζ, bconj_bconj,
      angCls_exp _ (by norm_num : (0 : ℝ) < 2), π_apply]
    congr 1
    congr 1
    dsimp [θ]
    field_simp

end Poincare4D.ActualPuncturedTorusQuadrant
