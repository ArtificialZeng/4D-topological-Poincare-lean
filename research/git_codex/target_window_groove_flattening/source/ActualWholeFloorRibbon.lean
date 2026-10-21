import ActualTwoGrooveFlattening

/-! The original closed normal-radius-two band, not just an open groove,
is exactly the A rim. This binds the complete old floor to its ribbon label. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.BingShrinking.Whitehead

theorem hookAPoint_radius_closed (c : Bool) (σ : ℝ) {ζ : ℂ} (hn : ‖ζ‖ ≤ 2) :
    hookARadius (hookAPoint c σ ζ) = 1 + ζ.re / 64 := by
  have hr := (abs_le.mp (Complex.abs_re_le_norm ζ)).1
  have hd : 0 ≤ 4 * (1 / 4 + wtr * ζ.re) := by unfold wtr; linarith
  unfold hookARadius
  rw [hookAPoint_re, hookAPoint_height]
  rw [show (4 * (1 / 4 + wtr * ζ.re) * Real.sin (φA σ)) ^ 2 +
      (4 * (1 / 4 + wtr * ζ.re) * Real.cos (φA σ)) ^ 2 =
      (4 * (1 / 4 + wtr * ζ.re)) ^ 2 by nlinarith [Real.sin_sq_add_cos_sq (φA σ)]]
  rw [Real.sqrt_sq hd]
  unfold wtr; ring

theorem bandPt_mem_aRim (c : Bool) {p : ℝ × ℂ} (hp : p ∈ Bpar) : aRim (bandPt c p) := by
  obtain ⟨σ, ζ⟩ := p
  obtain ⟨h1, h2, hn⟩ := hp
  rcases lt_or_ge σ sW1 with hσ1 | hσ1
  · have he := bandPt_arcI c h1 hσ1 ζ
    have hθ : ΘI σ ≤ 2 * Real.pi + θA := by
      rw [← Poincare4D.BingShrinking.Whitehead.ΘI_sW1]; unfold ΘI; linarith
    have hnorm : ‖(bandPt c (σ, ζ)).2 - 1‖ = 1 / 32 := by
      rw [he]; dsimp
      rw [add_sub_cancel_left, norm_mul, norm_bconj, hn]
      norm_num
    have hr : 0 ≤ (bandPt c (σ, ζ)).2.re := by
      have hh := Complex.abs_re_le_norm ((bandPt c (σ, ζ)).2 - 1)
      rw [hnorm] at hh
      have hh' := (abs_le.mp hh).1
      simp only [Complex.sub_re, Complex.one_re] at hh'
      linarith
    have hm : max (128 * ((bandPt c (σ, ζ)).1 - (2 * Real.pi + θA))) 0 = 0 :=
      max_eq_right (by rw [he]; dsimp; linarith)
    have hR : archARadius (bandPt c (σ, ζ)) = (bandPt c (σ, ζ)).2.re := by
      simp only [archARadius, hm, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq hr]
    have hs := nsq ((bandPt c (σ, ζ)).2 - 1)
    rw [hnorm] at hs
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at hs
    dsimp [aRim, grooveRadius]
    rw [hR]
    linarith
  · rcases le_or_gt σ sW2 with hσ2 | hσ2
    · rw [bandPt_hook c hσ1 hσ2]
      have hcoef : 0 ≤ 1 / 4 + wtr * ζ.re := by
        have hr := (abs_le.mp (Complex.abs_re_le_norm ζ)).1
        rw [hn] at hr
        unfold wtr; linarith
      have hθ : 0 ≤ 128 * ((hookAPoint c σ ζ).1 - (2 * Real.pi + θA)) := by
        rw [hookAPoint_height]
        exact mul_nonneg (by positivity) (cos_φA_nonneg hσ1 hσ2)
      have hR : archARadius (hookAPoint c σ ζ) = hookARadius (hookAPoint c σ ζ) := by
        simp only [archARadius, hookARadius, max_eq_left hθ]
      dsimp [aRim]
      rw [hR, hookAPoint_radius_closed c σ hn.le, hookAPoint_im]
      have hs := nsq ζ
      rw [hn] at hs
      have hc := sgn_sq c
      norm_num only [grooveRadius]
      nlinarith
    · have he := bandPt_arcIII c hσ2 h2 ζ
      have hθ : ΘIII σ ≤ 2 * Real.pi + θA := by
        rw [← Poincare4D.BingShrinking.Whitehead.ΘIII_sW2]; unfold ΘIII; linarith
      have hnorm : ‖(bandPt c (σ, ζ)).2 + 1‖ = 1 / 32 := by
        rw [he]; dsimp
        rw [show (-1 - (1 / 64 : ℂ) * bconj c ((starRingEnd ℂ) ζ)) + 1 =
            -((1 / 64 : ℂ) * bconj c ((starRingEnd ℂ) ζ)) by ring,
          norm_neg, norm_mul, norm_bconj, Complex.norm_conj, hn]
        norm_num
      have hr : (bandPt c (σ, ζ)).2.re ≤ 0 := by
        have hh := Complex.abs_re_le_norm ((bandPt c (σ, ζ)).2 + 1)
        rw [hnorm] at hh
        have hh' := (abs_le.mp hh).2
        simp only [Complex.add_re, Complex.one_re] at hh'
        linarith
      have hm : max (128 * ((bandPt c (σ, ζ)).1 - (2 * Real.pi + θA))) 0 = 0 :=
        max_eq_right (by rw [he]; dsimp; linarith)
      have hR : archARadius (bandPt c (σ, ζ)) = -(bandPt c (σ, ζ)).2.re := by
        simp only [archARadius, hm, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_of_nonpos hr]
      have hs := nsq ((bandPt c (σ, ζ)).2 + 1)
      rw [hnorm] at hs
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at hs
      dsimp [aRim, grooveRadius]
      rw [hR]
      nlinarith

/-- Closed-radius polar inverse at the actual A hook. This is the boundary
case of the strict inverse, retaining the original σ and ζ formulas. -/
theorem hookRim_parameters (c : Bool) {x : ℝ × ℂ}
    (hθ : 2 * Real.pi + θA ≤ x.1)
    (hx : (hookARadius x - 1) ^ 2 + x.2.im ^ 2 = grooveRadius ^ 2) :
    ∃ σ ζ, sW1 ≤ σ ∧ σ ≤ sW2 ∧ ‖ζ‖ = 2 ∧ hookAPoint c σ ζ = x := by
  have hR0 : 0 ≤ hookARadius x := Real.sqrt_nonneg _
  have hR : 31 / 32 ≤ hookARadius x := by
    norm_num [grooveRadius] at hx
    nlinarith [sq_nonneg x.2.im]
  have hrad : (31 / 32 : ℝ) ^ 2 ≤
      (128 * (x.1 - (2 * Real.pi + θA))) ^ 2 + x.2.re ^ 2 := by
    have hs := Real.sq_sqrt (show 0 ≤ x.2.re ^ 2 +
      (128 * (x.1 - (2 * Real.pi + θA))) ^ 2 by positivity)
    change hookARadius x ^ 2 = _ at hs
    nlinarith
  obtain ⟨ρ, φ, hρ, hρsq, hφ1, hφ2, hcos, hsin⟩ :=
    exists_hook_polar (by linarith) (by norm_num : (0 : ℝ) < 31 / 32) hrad
  have hρR : ρ = hookARadius x := by
    have hs := Real.sq_sqrt (show 0 ≤ x.2.re ^ 2 +
      (128 * (x.1 - (2 * Real.pi + θA))) ^ 2 by positivity)
    change hookARadius x ^ 2 = _ at hs
    nlinarith
  let ζ : ℂ := ((64 * (ρ - 1) : ℝ) : ℂ) + ((64 * sgn c * x.2.im : ℝ) : ℂ) * I
  have hζre : ζ.re = 64 * (ρ - 1) := by simp [ζ]
  have hζim : ζ.im = 64 * sgn c * x.2.im := by simp [ζ]
  have hn : ‖ζ‖ = 2 := by
    have hs := nsq ζ
    rw [hζre, hζim] at hs
    have hc := sgn_sq c
    rw [← hρR] at hx
    norm_num [grooveRadius] at hx
    nlinarith [norm_nonneg ζ]
  obtain ⟨hσ1, hσ2, hφ⟩ := hookA_param hφ1 hφ2
  refine ⟨cA - φ / κH, ζ, hσ1, hσ2, hn, ?_⟩
  apply Prod.ext
  · have he := hookAPoint_height c (cA - φ / κH) ζ
    rw [hφ, hζre] at he
    unfold wtr at he
    nlinarith
  · apply Complex.ext
    · rw [hookAPoint_re, hφ, hζre]
      unfold wtr
      nlinarith
    · rw [hookAPoint_im, hζim]
      cases c <;> norm_num [sgn]
      ring

/-- Every point on the closed actual A rim has a genuine radius-two band
parameter. No boundary-image or ball certificate is supplied. -/
theorem aRim_band_parameters (c : Bool) {x : ℝ × ℂ} (hw : x.1 ∈ windowInterval) (hx : aRim x) :
    ∃ p : ℝ × ℂ, p ∈ Bpar ∧ bandPt c p = x := by
  rcases lt_or_ge x.1 (2 * Real.pi + θA) with hθ | hθ
  · have hm : max (128 * (x.1 - (2 * Real.pi + θA))) 0 = 0 := max_eq_right (by linarith)
    have hR : archARadius x = |x.2.re| := by simp [archARadius, hm, Real.sqrt_sq_eq_abs]
    have heq := hx
    dsimp [aRim] at heq
    rw [hR] at heq
    by_cases hr : 0 ≤ x.2.re
    · rw [abs_of_nonneg hr] at heq
      have hn : ‖x.2 - 1‖ = 1 / 32 := by
        have hs := nsq (x.2 - 1)
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at hs
        norm_num [grooveRadius] at heq
        nlinarith [norm_nonneg (x.2 - 1)]
      let σ := (x.1 + 3 * Real.pi - 3 / 4) / 4
      let ζ : ℂ := (64 : ℂ) * bconj c (x.2 - 1)
      have h1 : sI ≤ σ := by have hh := hw.1; dsimp [σ, sI, thF'] at *; linarith
      have h2 : σ < sW1 := by dsimp [σ, sW1, θA] at *; linarith
      have hnζ : ‖ζ‖ = 2 := by dsimp [ζ]; rw [norm_mul, norm_bconj, hn]; norm_num
      refine ⟨(σ, ζ), ⟨h1, h2.le.trans (sW1_lt_sW2.le.trans sW2_lt_sIII.le), hnζ⟩, ?_⟩
      rw [bandPt_arcI c h1 h2]
      apply Prod.ext
      · dsimp [σ, ΘI]; ring
      · change 1 + (1 / 64 : ℂ) * bconj c (((64 : ℝ) : ℂ) * bconj c (x.2 - 1)) = x.2
        rw [bconj_real_mul, bconj_bconj]
        push_cast
        ring
    · rw [abs_of_neg (not_le.mp hr)] at heq
      have hn : ‖x.2 + 1‖ = 1 / 32 := by
        have hs := nsq (x.2 + 1)
        simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at hs
        norm_num [grooveRadius] at heq
        nlinarith [norm_nonneg (x.2 + 1)]
      let σ := (9 * Real.pi - 3 / 4 - x.1) / 4
      let ζ : ℂ := (starRingEnd ℂ) (bconj c (-((64 : ℂ) * (x.2 + 1))))
      have h1 : sW2 < σ := by dsimp [σ, sW2, θA] at *; linarith
      have h2 : σ ≤ sIII := by have hh := hw.1; dsimp [σ, sIII, thF'] at *; linarith
      have hnζ : ‖ζ‖ = 2 := by
        dsimp [ζ]; rw [Complex.norm_conj, norm_bconj, norm_neg, norm_mul, hn]; norm_num
      refine ⟨(σ, ζ), ⟨sI_lt_sW1.le.trans (sW1_lt_sW2.le.trans h1.le), h2, hnζ⟩, ?_⟩
      rw [bandPt_arcIII c h1 h2]
      apply Prod.ext
      · dsimp [σ, ΘIII]; ring
      · change -1 - (1 / 64 : ℂ) * bconj c ((starRingEnd ℂ)
          ((starRingEnd ℂ) (bconj c (-((64 : ℂ) * (x.2 + 1)))))) = x.2
        rw [starRingEnd_self_apply, bconj_bconj]
        ring
  · have hm : max (128 * (x.1 - (2 * Real.pi + θA))) 0 =
      128 * (x.1 - (2 * Real.pi + θA)) := max_eq_left (by linarith)
    have heq := hx
    change (archARadius x - 1) ^ 2 + x.2.im ^ 2 = grooveRadius ^ 2 at heq
    have hR : archARadius x = hookARadius x := by simp only [archARadius, hookARadius, hm]
    rw [hR] at heq
    obtain ⟨σ, ζ, h1, h2, hn, he⟩ := hookRim_parameters c hθ heq
    exact ⟨(σ, ζ), ⟨sI_lt_sW1.le.trans h1, h2.trans sW2_lt_sIII.le, hn⟩,
      (bandPt_hook c h1 h2 ζ).trans he⟩

theorem band_image_iff_aRim (c : Bool) {x : ℝ × ℂ} (hw : x.1 ∈ windowInterval) :
    x ∈ bandPt c '' Bpar ↔ aRim x := by
  constructor
  · rintro ⟨p, hp, rfl⟩; exact bandPt_mem_aRim c hp
  · intro hx; exact aRim_band_parameters c hw hx

end Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
