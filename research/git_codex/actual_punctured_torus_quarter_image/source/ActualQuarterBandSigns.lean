import ActualPuncturedTorusQuadrantSeed

/-! Literal floor quadrant image; DS160 geometric formulas retained with Codex compiler repairs. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPuncturedTorusQuadrant
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.BingShrinking.Whitehead

theorem pageQ_eq_floorQ : pageQ = floorQ false false := by
  ext q
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h3, h4, ?_⟩, by simpa [sgn] using h1, by simpa [sgn] using h2⟩
    have h5 : q.re + 1 ≤ ‖q + 1‖ := by
      have := Complex.re_le_norm (q + 1)
      simpa using this
    linarith
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
    exact ⟨by simpa [sgn] using h4, by simpa [sgn] using h5, h1, h2⟩

/-! ### The band half and the physical band point -/

theorem bandX_mem_Icc {σ : ℝ} (h1 : sI ≤ σ) (h2 : σ ≤ sIII) :
    1 / 4 ≤ bandX σ ∧ bandX σ ≤ 3 / 4 := by
  have hpos : 0 < sIII - sI := sub_pos.mpr sI_lt_sIII
  unfold bandX
  constructor
  · have : 0 ≤ (σ - sI) / (sIII - sI) := div_nonneg (by linarith) hpos.le
    linarith
  · have : (σ - sI) / (sIII - sI) ≤ 1 := by
      rw [div_le_one hpos]
      linarith
    linarith

theorem sI_add_sIII : sI + sIII = 2 * cA := by
  unfold sI sIII cA sW1 LH; ring

theorem bandX_cA : bandX cA = 1 / 2 := by
  unfold bandX
  have h : sIII - sI ≠ 0 := ne_of_gt (sub_pos.mpr sI_lt_sIII)
  have h2 : cA - sI = (sIII - sI) / 2 := by
    have := sI_add_sIII
    linarith
  rw [h2]
  field_simp
  norm_num

theorem bandX_le_half_iff {σ : ℝ} : bandX σ ≤ 1 / 2 ↔ σ ≤ cA := by
  have hX : bandX σ - 1 / 2 = (σ - cA) / (2 * (sIII - sI)) := by
    have h : sIII - sI ≠ 0 := ne_of_gt (sub_pos.mpr sI_lt_sIII)
    rw [show bandX σ = 1 / 4 + (σ - sI) / (sIII - sI) * (1 / 2) from rfl]
    field_simp
    have := sI_add_sIII
    linarith
  have hpos : 0 < 2 * (sIII - sI) := by
    have := sI_lt_sIII; linarith
  constructor
  · intro h
    have h2 : σ - cA ≤ 0 := by
      have h3 : (σ - cA) / (2 * (sIII - sI)) ≤ 0 := by
        rw [← hX]; linarith
      have h4 := (div_le_iff₀ hpos).mp h3
      simpa using h4
    linarith
  · intro h
    have h2 : σ - cA ≤ 0 := by linarith
    have h3 : (σ - cA) / (2 * (sIII - sI)) ≤ 0 := by
      rw [div_le_iff₀ hpos]
      nlinarith
    rw [← sub_nonpos, hX]
    exact h3

theorem sW1_lt_cA : sW1 < cA := by
  unfold cA
  linarith [LH_pos]

theorem cA_lt_sW2 : cA < sW2 := by
  unfold cA sW1 sW2 LH
  linarith [Real.two_le_pi]

theorem φA_cA : φA cA = 0 := by
  unfold φA
  ring

theorem cA_mem_Icc : sI ≤ cA ∧ cA ≤ sIII := by
  constructor
  · rw [cA_eq]; unfold sI; linarith [Real.pi_pos]
  · rw [cA_eq]; unfold sIII; linarith [Real.pi_pos]

theorem sin_φA_nonneg_iff {σ : ℝ} (h1 : sW1 ≤ σ) (h2 : σ ≤ sW2) :
    0 ≤ Real.sin (φA σ) ↔ σ ≤ cA := by
  have hmem := Poincare4D.ActualBoundaryPsi.TorusCore.φA_mem h1 h2
  have hφ : φA σ = -κH * (σ - cA) := rfl
  constructor
  · intro hs
    by_contra h
    have hgt : cA < σ := not_le.mp h
    have hneg : φA σ < 0 := by
      rw [hφ]
      nlinarith [κH_pos]
    have hpos : 0 < -φA σ := by linarith
    have hlt : -φA σ < Real.pi := by linarith [hmem.1]
    have hsin : 0 < Real.sin (-φA σ) := Real.sin_pos_of_pos_of_lt_pi hpos hlt
    rw [Real.sin_neg] at hsin
    linarith
  · intro hle
    have hnonneg : 0 ≤ φA σ := by
      rw [hφ]
      nlinarith [κH_pos]
    exact Real.sin_nonneg_of_mem_Icc ⟨hnonneg, by linarith [hmem.2, Real.pi_pos]⟩

/-! ### The explicit tube chart on the three band pieces -/

theorem tubeChart_band_arcI {σ : ℝ} (ζ : ℂ) (h1 : sI ≤ σ) (h2 : σ < sW1) :
    (tubeChart (((σ : ℝ) : Real.Angle), ζ)).2 = (1 / 4 : ℂ) + ((1 / 256 : ℝ) : ℂ) * ζ := by
  rw [tubeChart_arcI (lt_of_lt_of_le sW4_lt_sI h1) h2 ζ]
  have hθ1 : 1 ≤ ΘI σ := by
    have h : ΘI σ ≥ thF' := by unfold ΘI; unfold sI at h1; rw [thF']; linarith
    linarith [thF'_ge_one]
  have hθ2 : 3 / 8 + 1 / 128 ≤ ΘI σ := by
    have h : ΘI σ ≥ thF' := by unfold ΘI; unfold sI at h1; rw [thF']; linarith
    linarith [thF'_ge]
  simp only [arcMap]
  rw [AI_of_ge hθ1, WI_of_ge hθ2]
  simp [frameMap, lq, wtr]

theorem tubeChart_band_hookA {σ : ℝ} (ζ : ℂ) (h1 : sW1 ≤ σ) (h2 : σ ≤ sW2) :
    (tubeChart (((σ : ℝ) : Real.Angle), ζ)).2 =
      (((1 / 4 + wtr * ζ.re) * Real.sin (φA σ) : ℝ) : ℂ) + ((wtr * ζ.im : ℝ) : ℂ) * I := by
  exact congrArg Prod.snd (tubeChart_hookA h1 h2 ζ)

theorem tubeChart_band_arcIII {σ : ℝ} (ζ : ℂ) (h1 : sW2 < σ) (h2 : σ ≤ sIII) :
    (tubeChart (((σ : ℝ) : Real.Angle), ζ)).2 =
      -((1 / 4 : ℝ) : ℂ) - ((1 / 256 : ℝ) : ℂ) * (starRingEnd ℂ) ζ := by
  rw [tubeChart_arcIII h1 (lt_of_le_of_lt h2 sIII_lt_sW3) ζ]
  have hθ1 : 1 ≤ ΘIII σ := by
    have h : ΘIII σ ≥ thF' := by unfold ΘIII; unfold sIII at h2; rw [thF']; linarith
    linarith [thF'_ge_one]
  have hθ2 : 3 / 8 + 1 / 128 ≤ ΘIII σ := by
    have h : ΘIII σ ≥ thF' := by unfold ΘIII; unfold sIII at h2; rw [thF']; linarith
    linarith [thF'_ge]
  simp only [arcMap, AIII, WIII]
  rw [AI_of_ge hθ1, WI_of_ge hθ2]
  simp [frameMap, lq, wtr, Complex.exp_pi_mul_I]
  ring

/-! ### The physical band point in the three pieces -/

theorem bandPt_snd_arcI (c : Bool) {σ : ℝ} (ζ : ℂ) (h1 : sI ≤ σ) (h2 : σ < sW1) :
    (bandPt c (σ, ζ)).2 = 1 + ((1 / 64 : ℝ) : ℂ) * bconj c ζ := by
  show 4 * bconj c (tubeChart (((σ : ℝ) : Real.Angle), ζ)).2 = 1 + ((1 / 64 : ℝ) : ℂ) * bconj c ζ
  rw [tubeChart_band_arcI ζ h1 h2]
  cases c <;> apply Complex.ext <;> norm_num [bconj] <;> ring

theorem bandPt_snd_hookA (c : Bool) {σ : ℝ} (ζ : ℂ) (h1 : sW1 ≤ σ) (h2 : σ ≤ sW2) :
    (bandPt c (σ, ζ)).2 =
      (((1 + (bconj c ζ).re / 64) * Real.sin (φA σ) : ℝ) : ℂ) +
        (((bconj c ζ).im / 64 : ℝ) : ℂ) * I := by
  show 4 * bconj c (tubeChart (((σ : ℝ) : Real.Angle), ζ)).2 = _
  rw [tubeChart_band_hookA ζ h1 h2]
  cases c
  · simp only [bconj, Bool.false_eq_true, ↓reduceIte]
    apply Complex.ext <;> simp [wtr] <;> ring
  · simp only [bconj, ↓reduceIte]
    apply Complex.ext <;> simp [wtr] <;> ring

theorem bandPt_snd_arcIII (c : Bool) {σ : ℝ} (ζ : ℂ) (h1 : sW2 < σ) (h2 : σ ≤ sIII) :
    (bandPt c (σ, ζ)).2 =
      -1 - ((1 / 64 : ℝ) : ℂ) * (starRingEnd ℂ) (bconj c ζ) := by
  show 4 * bconj c (tubeChart (((σ : ℝ) : Real.Angle), ζ)).2 = _
  rw [tubeChart_band_arcIII ζ h1 h2]
  cases c <;> apply Complex.ext <;> norm_num [bconj] <;> ring

theorem bandPt_snd_im (c : Bool) {p : ℝ × ℂ} (hp : p ∈ Bpar) :
    (bandPt c p).2.im = (bconj c p.2).im / 64 := by
  obtain ⟨σ, ζ⟩ := p
  obtain ⟨h1, h2, h3⟩ := hp
  rcases lt_or_ge σ sW1 with hI | hII
  · rw [bandPt_snd_arcI c ζ h1 hI]
    simp
    ring
  · rcases le_or_gt σ sW2 with hA | hIII
    · rw [bandPt_snd_hookA c ζ hII hA]
      simp
    · rw [bandPt_snd_arcIII c ζ hIII h2]
      simp [Complex.conj_im]
      ring


theorem bandPt_re_nonneg_iff (c : Bool) {p : ℝ × ℂ} (hp : p ∈ Bpar) :
    0 ≤ (bandPt c p).2.re ↔ p.1 ≤ cA := by
  rcases p with ⟨σ, ζ⟩
  rcases hp with ⟨h1, h2, hn⟩
  have hb : |(bconj c ζ).re| ≤ 2 := by
    calc |(bconj c ζ).re| ≤ ‖bconj c ζ‖ := Complex.abs_re_le_norm _
         _ = 2 := by rw [norm_bconj, hn]
  have hp : 0 < 1 + (bconj c ζ).re / 64 := by linarith [(abs_le.mp hb).1]
  rcases lt_or_ge σ sW1 with hi | ha
  · rw [bandPt_snd_arcI c ζ h1 hi]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    constructor
    · intro _; exact le_trans hi.le sW1_lt_cA.le
    · intro _; linarith [(abs_le.mp hb).1]
  · rcases le_or_gt σ sW2 with ha2 | hi3
    · rw [bandPt_snd_hookA c ζ ha ha2]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      rw [mul_nonneg_iff_of_pos_left hp]
      exact sin_φA_nonneg_iff ha ha2
    · rw [bandPt_snd_arcIII c ζ hi3 h2]
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.conj_re]
      constructor
      · intro hc; linarith [(abs_le.mp hb).1]
      · intro hc; linarith [cA_lt_sW2]

theorem bandPt_quadrant_iff (c : Bool) {p : ℝ × ℂ} (hp : p ∈ Bpar) :
    bandPt c p ∈ quadrant false false ↔ p.1 ≤ cA ∧ 0 ≤ (bconj c p.2).im := by
  change (0 ≤ sgn false * (bandPt c p).2.re ∧ 0 ≤ sgn false * (bandPt c p).2.im) ↔ _
  simp only [sgn, Bool.false_eq_true, ite_false, one_mul]
  rw [bandPt_re_nonneg_iff c hp, bandPt_snd_im c hp]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩

end Poincare4D.ActualPuncturedTorusQuadrant
