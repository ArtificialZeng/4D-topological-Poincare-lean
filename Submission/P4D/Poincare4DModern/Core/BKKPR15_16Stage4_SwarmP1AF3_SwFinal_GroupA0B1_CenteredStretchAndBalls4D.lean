/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1LinkA_01A_MasterChartAndStretch4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Group A0B1: Centered Coordinate-1 Stretch & Two-Ball Wall Enclosure (`SwFinal_GroupA0B1`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B1_CenteredStretchAndBalls4D`)

Exports `swFinalGroupA0B_centered_coord1_stretch_euc4` and `swFinalGroupA0B_neckWall_twoClosedBalls`.
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section CenteredStretch

private lemma swFinalGroupA0B_smoothTransition_deriv_zero_of_neg {x : ℝ} (hx : x < 0) :
    deriv Real.smoothTransition x = 0 := by
  have hEq : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (Iio_mem_nhds hx) fun t ht => Real.smoothTransition.zero_of_nonpos ht.le
  exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hEq).deriv

/-- **Centered `z₁`-Stretch Diffeomorphism (`swFinalGroupA0B_centered_coord1_stretch_euc4`)**:
Global `SmoothEucDiffeo 4` centered at any `c₁` with `|c₁| ≤ (3/4)*R_b` (`0 < lam ≤ 1/4`),
preserving coordinates `(0, 2, 3)`, fixing points outside `suppOpen`, stretching `|z 1 - c₁| ≤ lam * R_b`
linearly onto `[-R_b, R_b]`, keeping `(g z) 1 ≠ c₁` EVERYWHERE (including fade zones) when
`lam * R_b < |z 1 - c₁|`, and preserving sign/magnitude when `c₁ = 0`. -/
theorem swFinalGroupA0B_centered_coord1_stretch_euc4
    {c₁ lam R_b R_c a₀ b₀ δ₀ a₂ b₂ δ₂ a₃ b₃ δ₃ : ℝ}
    (hlam0 : 0 < lam) (hlam4 : lam ≤ 1 / 4) (hRb0 : 0 < R_b) (hRbc : R_b < R_c)
    (hc1 : |c₁| ≤ (3 / 4) * R_b) (hδ₀ : 0 < δ₀) (hδ₂ : 0 < δ₂) (hδ₃ : 0 < δ₃) :
    let suppOpen : Set Euc4 :=
      {z : Euc4 | z 0 ∈ Ioo (a₀ - δ₀) (b₀ + δ₀) ∧ |z 1| < R_c ∧
        z 2 ∈ Ioo (a₂ - δ₂) (b₂ + δ₂) ∧ z 3 ∈ Ioo (a₃ - δ₃) (b₃ + δ₃)}
    ∃ g : SmoothEucDiffeo 4,
      (∀ z : Euc4, (g.toEquiv z) 0 = z 0 ∧ (g.toEquiv z) 2 = z 2 ∧ (g.toEquiv z) 3 = z 3) ∧
      (∀ z : Euc4, z ∉ suppOpen → g.toEquiv z = z) ∧
      (∀ z : Euc4, z 0 ∈ Icc a₀ b₀ → |z 1 - c₁| ≤ lam * R_b →
        z 2 ∈ Icc a₂ b₂ → z 3 ∈ Icc a₃ b₃ →
        g.toEquiv z = WithLp.toLp 2 ![z 0, (z 1 - c₁) / lam, z 2, z 3]) ∧
      (∀ z : Euc4, z 0 ∈ Icc a₀ b₀ → lam * R_b < |z 1 - c₁| → |z 1| < R_c →
        z 2 ∈ Icc a₂ b₂ → z 3 ∈ Icc a₃ b₃ →
        R_b < |(g.toEquiv z) 1| ∧ |(g.toEquiv z) 1| < R_c) ∧
      (∀ z : Euc4, lam * R_b < |z 1 - c₁| → (g.toEquiv z) 1 ≠ c₁) ∧
      (c₁ = 0 → ∀ z : Euc4,
        (0 < z 1 → z 1 ≤ (g.toEquiv z) 1) ∧
        (z 1 < 0 → (g.toEquiv z) 1 ≤ z 1) ∧
        (|z 1| < R_c → |(g.toEquiv z) 1| < R_c) ∧
        (z 0 ∈ Icc a₀ b₀ → z 3 ∈ Icc a₃ b₃ →
          let d := 1 - (1 - lam) * swV3BGlue04Bump1D a₂ b₂ δ₂ (z 2)
          (|z 1| ≤ R_b * d ∨ |(g.toEquiv z) 1| ≤ R_b) → (g.toEquiv z) 1 = z 1 / d)) := by
  intro suppOpen
  let χ : Euc4 → ℝ := fun z =>
    swV3BGlue04Bump1D a₀ b₀ δ₀ (z 0) * swV3BGlue04Bump1D a₂ b₂ δ₂ (z 2) *
      swV3BGlue04Bump1D a₃ b₃ δ₃ (z 3)
  let q : ℝ → ℝ := fun s => (s ^ 2 - R_b ^ 2) / (R_c ^ 2 - R_b ^ 2)
  let σ : ℝ → ℝ := fun s => Real.smoothTransition (q s)
  let F : Euc4 → Euc4 := fun z =>
    WithLp.toLp 2 ![z 0, z 1 - χ z * (1 - σ (z 1)) * ((1 - lam) * z 1 - c₁), z 2, z 3]
  have hden : 0 < R_c ^ 2 - R_b ^ 2 := by nlinarith
  have hχ_cd : ContDiff ℝ ∞ χ :=
    (((swV3BGlue04Bump1D_contDiff a₀ b₀ δ₀).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).mul
      ((swV3BGlue04Bump1D_contDiff a₂ b₂ δ₂).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)).mul
      ((swV3BGlue04Bump1D_contDiff a₃ b₃ δ₃).comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff)
  have hχ_bd (z : Euc4) : 0 ≤ χ z ∧ χ z ≤ 1 := by
    have h0 := swV3BGlue04Bump1D_bounds a₀ b₀ δ₀ (z 0)
    have h2 := swV3BGlue04Bump1D_bounds a₂ b₂ δ₂ (z 2)
    have h3 := swV3BGlue04Bump1D_bounds a₃ b₃ δ₃ (z 3)
    exact ⟨mul_nonneg (mul_nonneg h0.1 h2.1) h3.1,
      (mul_le_mul (mul_le_mul h0.2 h2.2 h2.1 zero_le_one) h3.2 h3.1 (by norm_num)).trans_eq (by norm_num)⟩
  have hσ_cd : ContDiff ℝ ∞ σ :=
    Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)
  have hF_cd : ContDiff ℝ ∞ F := by
    have hp (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact hp 0
    · exact (hp 1).sub ((hχ_cd.mul (contDiff_const.sub (hσ_cd.comp (hp 1)))).mul
        ((contDiff_const.mul (hp 1)).sub contDiff_const))
    · exact hp 2
    · exact hp 3
  have hF_oth : ∀ (z : Euc4) (k : Fin 4), k ≠ 1 → F z k = z k := fun z k hk => by
    fin_cases k <;> first | rfl | exact (hk rfl).elim
  have hF_deriv (z : Euc4) :
      lam ≤ deriv (fun t : ℝ => F (z + t • EuclideanSpace.single 1 (1 : ℝ)) 1) 0 := by
    have hslice : (fun t : ℝ => F (z + t • EuclideanSpace.single 1 (1 : ℝ)) 1) =
        fun t : ℝ => (z 1 + t) - χ z * (1 - σ (z 1 + t)) * ((1 - lam) * (z 1 + t) - c₁) := by
      funext t
      have h0 : (z + t • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) 0 = z 0 := by simp [EuclideanSpace.single]
      have h1 : (z + t • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) 1 = z 1 + t := by simp [EuclideanSpace.single]
      have h2 : (z + t • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) 2 = z 2 := by simp [EuclideanSpace.single]
      have h3 : (z + t • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) 3 = z 3 := by simp [EuclideanSpace.single]
      change (z + t • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) 1 -
        χ (z + t • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) *
          (1 - σ ((z + t • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) 1)) *
          ((1 - lam) * (z + t • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) 1 - c₁) = _
      simp only [χ, h0, h1, h2, h3]
    rw [hslice]
    have hu : HasDerivAt (fun t : ℝ => z 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (z 1)
    have hq_d : HasDerivAt q (2 * z 1 / (R_c ^ 2 - R_b ^ 2)) (z 1) :=
      (by simpa using (hasDerivAt_pow 2 (z 1)).sub_const (R_b ^ 2) :
        HasDerivAt (fun s : ℝ => s ^ 2 - R_b ^ 2) (2 * z 1) (z 1)).div_const (R_c ^ 2 - R_b ^ 2)
    have hst_d : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (q (z 1))) (q (z 1)) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
    have hσ_d : HasDerivAt (fun t : ℝ => σ (z 1 + t))
        (deriv Real.smoothTransition (q (z 1)) * (2 * z 1 / (R_c ^ 2 - R_b ^ 2))) 0 := by
      have h1 : HasDerivAt σ (deriv Real.smoothTransition (q (z 1)) * (2 * z 1 / (R_c ^ 2 - R_b ^ 2))) (z 1) :=
        hst_d.comp (z 1) hq_d
      simpa only [Function.comp_def, mul_one] using
        (by rw [add_zero]; exact h1 : HasDerivAt σ _ (z 1 + 0)).comp 0 hu
    have hlin_d : HasDerivAt (fun t : ℝ => (1 - lam) * (z 1 + t) - c₁) (1 - lam) 0 := by
      simpa using (hu.const_mul (1 - lam)).sub_const c₁
    have h1mσ_d : HasDerivAt (fun t : ℝ => 1 - σ (z 1 + t))
        (-(deriv Real.smoothTransition (q (z 1)) * (2 * z 1 / (R_c ^ 2 - R_b ^ 2)))) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hσ_d
    have hsub := hu.fun_sub ((h1mσ_d.const_mul (χ z)).fun_mul hlin_d)
    rw [hsub.deriv, add_zero]
    have hst_nn : 0 ≤ deriv Real.smoothTransition (q (z 1)) :=
      swBBPush_smoothTransition_deriv_props.1 (q (z 1))
    have hσ0 : 0 ≤ σ (z 1) := Real.smoothTransition.nonneg _
    have hσ1 : σ (z 1) ≤ 1 := Real.smoothTransition.le_one _
    have hterm1 : lam ≤ 1 - χ z * (1 - σ (z 1)) * (1 - lam) := by
      have h1 : χ z * (1 - σ (z 1)) ≤ 1 := by nlinarith [(hχ_bd z).1, (hχ_bd z).2]
      nlinarith [(hχ_bd z).1]
    have hterm2 : 0 ≤ χ z * (deriv Real.smoothTransition (q (z 1)) * (2 * z 1 / (R_c ^ 2 - R_b ^ 2))) *
        ((1 - lam) * z 1 - c₁) := by
      by_cases hlt : |z 1| < R_b
      · have hqneg : q (z 1) < 0 := by
          apply div_neg_of_neg_of_pos _ hden
          have : (z 1) ^ 2 < R_b ^ 2 := by rw [← sq_abs (z 1)]; nlinarith [abs_nonneg (z 1)]
          linarith
        rw [swFinalGroupA0B_smoothTransition_deriv_zero_of_neg hqneg]; norm_num
      · push Not at hlt
        have hcz : c₁ * z 1 ≤ |c₁| * |z 1| := (le_abs_self _).trans_eq (abs_mul c₁ (z 1))
        have hpos_prod : 0 ≤ z 1 * ((1 - lam) * z 1 - c₁) := by
          have hsq : (z 1) ^ 2 = |z 1| ^ 2 := (sq_abs (z 1)).symm
          nlinarith [abs_nonneg (z 1)]
        have hEq : χ z * (deriv Real.smoothTransition (q (z 1)) * (2 * z 1 / (R_c ^ 2 - R_b ^ 2))) *
            ((1 - lam) * z 1 - c₁) =
            2 * χ z * deriv Real.smoothTransition (q (z 1)) * (z 1 * ((1 - lam) * z 1 - c₁)) /
              (R_c ^ 2 - R_b ^ 2) := by ring
        rw [hEq]
        exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hχ_bd z).1) hst_nn) hpos_prod) hden.le
    linarith
  obtain ⟨Φ, hΦ_eq, hΦ_cd, hΦinv_cd⟩ := swBBPush_fiberwise_euc4_diffeo 1 hF_cd hF_oth hlam0 hF_deriv
  let g : SmoothEucDiffeo 4 := ⟨Φ.symm.toEquiv, hΦinv_cd, hΦ_cd⟩
  have hFg (z : Euc4) : F (g.toEquiv z) = z := by
    change F (Φ.symm z) = z; rw [← hΦ_eq, Φ.apply_symm_apply]
  have hg_keep (z : Euc4) : (g.toEquiv z) 0 = z 0 ∧ (g.toEquiv z) 2 = z 2 ∧ (g.toEquiv z) 3 = z 3 := by
    have h := hFg z
    exact ⟨(hF_oth _ 0 (by decide)).symm.trans (congrArg (fun v : Euc4 => v 0) h),
           (hF_oth _ 2 (by decide)).symm.trans (congrArg (fun v : Euc4 => v 2) h),
           (hF_oth _ 3 (by decide)).symm.trans (congrArg (fun v : Euc4 => v 3) h)⟩
  have hF_fix (z : Euc4) (hz : z ∉ suppOpen) : F z = z := by
    have hterm : χ z * (1 - σ (z 1)) = 0 := by
      by_cases h0 : z 0 ∈ Ioo (a₀ - δ₀) (b₀ + δ₀)
      · by_cases h1 : |z 1| < R_c
        · by_cases h2 : z 2 ∈ Ioo (a₂ - δ₂) (b₂ + δ₂)
          · have h3 : z 3 ≤ a₃ - δ₃ ∨ b₃ + δ₃ ≤ z 3 := by
              have hn : z 3 ∉ Ioo (a₃ - δ₃) (b₃ + δ₃) := fun h => hz ⟨h0, h1, h2, h⟩
              simpa only [mem_Ioo, not_and_or, not_lt] using hn
            simp [χ, swV3BGlue04Bump1D_eq_zero hδ₃ h3]
          · simp [χ, swV3BGlue04Bump1D_eq_zero hδ₂ (by simpa only [mem_Ioo, not_and_or, not_lt] using h2)]
        · have hge : R_c ≤ |z 1| := not_lt.mp h1
          have hsq : R_c ^ 2 ≤ (z 1) ^ 2 := by rw [← sq_abs (z 1)]; nlinarith [abs_nonneg (z 1)]
          have hσ1 : σ (z 1) = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr (by linarith))
          rw [hσ1, sub_self, mul_zero]
      · simp [χ, swV3BGlue04Bump1D_eq_zero hδ₀ (by simpa only [mem_Ioo, not_and_or, not_lt] using h0)]
    ext i; fin_cases i
    · rfl
    · change z 1 - χ z * (1 - σ (z 1)) * ((1 - lam) * z 1 - c₁) = z 1; rw [hterm, zero_mul, sub_zero]
    · rfl
    · rfl
  have hχ_one (w : Euc4) (h0 : w 0 ∈ Icc a₀ b₀) (h2 : w 2 ∈ Icc a₂ b₂) (h3 : w 3 ∈ Icc a₃ b₃) : χ w = 1 := by
    dsimp only [χ]
    rw [swV3BGlue04Bump1D_eq_one hδ₀ h0.1 h0.2, swV3BGlue04Bump1D_eq_one hδ₂ h2.1 h2.2,
      swV3BGlue04Bump1D_eq_one hδ₃ h3.1 h3.2, mul_one, mul_one]
  refine ⟨g, hg_keep, fun z hz => ?_, fun z h0 h1 h2 h3 => ?_, fun z h0 h1 h1c h2 h3 => ?_,
    fun z h1 => ?_, fun hc0 z => ?_⟩
  · change Φ.symm z = z; exact Φ.injective (by rw [Φ.apply_symm_apply, hΦ_eq, hF_fix z hz])
  · let w : Euc4 := WithLp.toLp 2 ![z 0, (z 1 - c₁) / lam, z 2, z 3]
    have hw1 : |w 1| ≤ R_b := by
      change |(z 1 - c₁) / lam| ≤ R_b
      rw [abs_div, abs_of_pos hlam0, div_le_iff₀ hlam0]; linarith
    have hσ0 : σ (w 1) = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by rw [← sq_abs (w 1)]; nlinarith [abs_nonneg (w 1)]) hden.le)
    have hFw : F w = z := by
      ext i; fin_cases i
      · rfl
      · change w 1 - χ w * (1 - σ (w 1)) * ((1 - lam) * w 1 - c₁) = z 1
        rw [hχ_one w h0 h2 h3, hσ0]; change (z 1 - c₁) / lam - 1 * (1 - 0) * ((1 - lam) * ((z 1 - c₁) / lam) - c₁) = z 1
        field_simp [hlam0.ne']; ring
      · rfl
      · rfl
    change Φ.symm z = w; exact Φ.injective (by rw [Φ.apply_symm_apply, hΦ_eq, hFw])
  · set w := g.toEquiv z
    have hkw := hg_keep z
    have hz1 : z 1 = w 1 - χ w * (1 - σ (w 1)) * ((1 - lam) * w 1 - c₁) :=
      (congrArg (fun v : Euc4 => v 1) (hFg z)).symm
    refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      have hσ0 : σ (w 1) = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by rw [← sq_abs (w 1)]; nlinarith [abs_nonneg (w 1)]) hden.le)
      rw [hχ_one w (hkw.1.symm ▸ h0) (hkw.2.1.symm ▸ h2) (hkw.2.2.symm ▸ h3), hσ0] at hz1
      have hsub : z 1 - c₁ = lam * w 1 := by linarith
      rw [hsub, abs_mul, abs_of_pos hlam0] at h1; nlinarith
    · by_contra hge; push Not at hge
      have hσ1 : σ (w 1) = 1 := Real.smoothTransition.one_of_one_le
        ((one_le_div hden).mpr (by rw [← sq_abs (w 1)]; nlinarith [abs_nonneg (w 1)]))
      rw [hσ1, sub_self, mul_zero, zero_mul, sub_zero] at hz1
      rw [hz1] at h1c; linarith
  · intro heq
    set w := g.toEquiv z
    have hz1 : z 1 = w 1 - χ w * (1 - σ (w 1)) * ((1 - lam) * w 1 - c₁) :=
      (congrArg (fun v : Euc4 => v 1) (hFg z)).symm
    rw [heq] at hz1
    have hdiff : z 1 - c₁ = χ w * (1 - σ c₁) * lam * c₁ := by linarith
    have hfac0 : 0 ≤ χ w * (1 - σ c₁) * lam :=
      mul_nonneg (mul_nonneg (hχ_bd w).1 (sub_nonneg.mpr (Real.smoothTransition.le_one _))) hlam0.le
    have hfac1 : χ w * (1 - σ c₁) ≤ 1 := by
      have := Real.smoothTransition.nonneg (q c₁); nlinarith [(hχ_bd w).1, (hχ_bd w).2]
    have hab : |z 1 - c₁| ≤ lam * |c₁| := by
      have hflam : χ w * (1 - σ c₁) * lam ≤ lam := by nlinarith
      rw [hdiff, abs_mul, abs_of_nonneg hfac0]; nlinarith [abs_nonneg c₁]
    nlinarith
  · subst hc0
    set w := g.toEquiv z
    have hz1 : z 1 = w 1 * (1 - χ w * (1 - σ (w 1)) * (1 - lam)) := by
      have h := (congrArg (fun v : Euc4 => v 1) (hFg z)).symm
      change z 1 = w 1 - χ w * (1 - σ (w 1)) * ((1 - lam) * w 1 - 0) at h; linarith
    have hcoef_lo : lam ≤ 1 - χ w * (1 - σ (w 1)) * (1 - lam) := by
      have h1 : χ w * (1 - σ (w 1)) ≤ 1 := by
        have := Real.smoothTransition.nonneg (q (w 1)); nlinarith [(hχ_bd w).1, (hχ_bd w).2]
      nlinarith [(hχ_bd w).1]
    have hcoef_hi : 1 - χ w * (1 - σ (w 1)) * (1 - lam) ≤ 1 := by
      have h1 : 0 ≤ χ w * (1 - σ (w 1)) * (1 - lam) :=
        mul_nonneg (mul_nonneg (hχ_bd w).1 (sub_nonneg.mpr (Real.smoothTransition.le_one _))) (by linarith)
      linarith
    refine ⟨fun hpos => ?_, fun hneg => ?_, fun hlt => ?_, fun h0 h3 hbd => ?_⟩
    · have hwpos : 0 < w 1 := by nlinarith
      nlinarith
    · have hwneg : w 1 < 0 := by nlinarith
      nlinarith
    · by_contra hge; push Not at hge
      have hσ1 : σ (w 1) = 1 := Real.smoothTransition.one_of_one_le
        ((one_le_div hden).mpr (by rw [← sq_abs (w 1)]; nlinarith [abs_nonneg (w 1)]))
      rw [hσ1, sub_self, mul_zero, zero_mul, sub_zero, mul_one] at hz1
      rw [hz1] at hlt; linarith
    · set d := 1 - (1 - lam) * swV3BGlue04Bump1D a₂ b₂ δ₂ (z 2)
      have hb2 := swV3BGlue04Bump1D_bounds a₂ b₂ δ₂ (z 2)
      have hd_pos : 0 < d := by nlinarith
      rcases hbd with hz1_bd | hw1_bd
      · let q₀ : Euc4 := WithLp.toLp 2 ![z 0, z 1 / d, z 2, z 3]
        have hq1 : |q₀ 1| ≤ R_b := by
          change |z 1 / d| ≤ R_b; rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]; exact hz1_bd
        have hσq : σ (q₀ 1) = 0 := Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by rw [← sq_abs (q₀ 1)]; nlinarith [abs_nonneg (q₀ 1)]) hden.le)
        have hχq : χ q₀ = swV3BGlue04Bump1D a₂ b₂ δ₂ (z 2) := by
          dsimp only [χ]
          rw [show q₀ 0 = z 0 from rfl, show q₀ 2 = z 2 from rfl, show q₀ 3 = z 3 from rfl,
            swV3BGlue04Bump1D_eq_one hδ₀ h0.1 h0.2, swV3BGlue04Bump1D_eq_one hδ₃ h3.1 h3.2, one_mul, mul_one]
        have hFq : F q₀ = z := by
          ext i; fin_cases i
          · rfl
          · change z 1 / d - χ q₀ * (1 - σ (q₀ 1)) * ((1 - lam) * (z 1 / d) - 0) = z 1
            rw [hχq, hσq]
            calc z 1 / d - swV3BGlue04Bump1D a₂ b₂ δ₂ (z 2) * (1 - 0) * ((1 - lam) * (z 1 / d) - 0)
                = (1 - (1 - lam) * swV3BGlue04Bump1D a₂ b₂ δ₂ (z 2)) * (z 1 / d) := by ring
              _ = d * (z 1 / d) := rfl
              _ = z 1 := mul_div_cancel₀ _ hd_pos.ne'
          · rfl
          · rfl
        have hgw : w = q₀ := Φ.injective (by change Φ (Φ.symm z) = Φ q₀; rw [Φ.apply_symm_apply, hΦ_eq, hFq])
        rw [hgw]; rfl
      · have hσw : σ (w 1) = 0 := Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by rw [← sq_abs (w 1)]; nlinarith [abs_nonneg (w 1)]) hden.le)
        have hkw := hg_keep z
        have hχw : χ w = swV3BGlue04Bump1D a₂ b₂ δ₂ (z 2) := by
          dsimp only [χ]; rw [hkw.1, hkw.2.1, hkw.2.2,
            swV3BGlue04Bump1D_eq_one hδ₀ h0.1 h0.2, swV3BGlue04Bump1D_eq_one hδ₃ h3.1 h3.2, one_mul, mul_one]
        rw [hχw, hσw] at hz1
        have hmul : z 1 = w 1 * d := by dsimp only [d]; linarith
        rw [hmul, mul_div_cancel_right₀ _ hd_pos.ne']

end CenteredStretch

/-! ## Section 2: Wide-`z₃` (`[19/16, 5/4]` Fade) Flank-Safe Unsheared 2-Hit Finger -/


section NeckWallTwoBalls

/-- **Two-Ball Interior Wall-Band Enclosure (`swFinalGroupA0B_neckWall_twoClosedBalls`)**:
Encloses BOTH `u 1 > 0` and `u 1 < 0` interior B-partner wall bands from
`swFinalGroupA0B_neckSafe_centered_torusDock_push` inside two pairwise-disjoint closed 2-discs
`closedBall (w 0) r_bad`, `closedBall (w 1) r_bad` strictly inside `ball 0 R_src` and strictly
separated from EVERY puncture collar inside `closedBall 0 r_x` (`SwFinal_98B` `hr0/hrR/hw_in/hw_disj/hw_avoid_col`). -/
theorem swFinalGroupA0B_neckWall_twoClosedBalls
    {r_x r_1 r_2 R_src r_bad R_bad : ℝ}
    (hrx : 0 < r_x) (hr1 : r_x < r_1) (hr12 : r_1 < r_2) (_hr2 : r_2 < R_src)
    (hbad : r_2 * ((9 * (1 / 4096 : ℝ) * (3 / 8)) / r_x) + (r_2 - r_1) / 2 +
      r_2 * ((9 * (1 / 4096 : ℝ) * (3 / 8)) / r_x) ^ 2 ≤ r_bad)
    (_hr0 : 0 < r_bad) (_hrR : r_bad < R_bad)
    (hRin : (r_1 + r_2) / 2 + R_bad < R_src) (hRout : R_bad < (r_1 + r_2) / 2 - r_x) :
    let r_mid : ℝ := (r_1 + r_2) / 2
    let w : Fin 2 → Euc 2 := ![WithLp.toLp 2 ![0, r_mid], WithLp.toLp 2 ![0, -r_mid]]
    let a_0 : ℝ := (9 * (1 / 4096 : ℝ) * (3 / 8)) / r_x
    (∀ i : Fin 2, ‖w i‖ + R_bad < R_src) ∧
    (Pairwise fun i₁ i₂ : Fin 2 => R_bad + R_bad < ‖w i₁ - w i₂‖) ∧
    (∀ (i : Fin 2) (u_c : Euc 2) (ρ_c : ℝ), ‖u_c‖ + ρ_c ≤ r_x → R_bad + ρ_c < ‖w i - u_c‖) ∧
    (∀ (r c s : ℝ), r ∈ Icc r_1 r_2 → c ^ 2 + s ^ 2 = 1 → |c| ≤ a_0 →
      (0 < s → WithLp.toLp 2 ![r * c, r * s] ∈ closedBall (w 0) r_bad) ∧
      (s < 0 → WithLp.toLp 2 ![r * c, r * s] ∈ closedBall (w 1) r_bad)) := by
  intro r_mid w a_0
  have hrmid_pos : 0 < r_mid := by dsimp [r_mid]; linarith
  have hw_norm (i : Fin 2) : ‖w i‖ = r_mid := by
    have hsq : ‖w i‖ ^ 2 = r_mid ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; fin_cases i <;> simp [w, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (w i)]
  have hnorm_l1 (v : Euc 2) : ‖v‖ ≤ |v 0| + |v 1| := by
    have hsq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hle : ‖v‖ ^ 2 ≤ (|v 0| + |v 1|) ^ 2 := by rw [hsq, add_sq, sq_abs, sq_abs]; nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]
    nlinarith [norm_nonneg v, abs_nonneg (v 0), abs_nonneg (v 1)]
  refine ⟨fun i => by rw [hw_norm i]; exact hRin, fun i₁ i₂ hne => ?_, fun i u_c ρ_c huc => ?_, fun r c s hr hcs hc => ?_⟩
  · have hdist : ‖w i₁ - w i₂‖ = 2 * r_mid := by
      have hsq : ‖w i₁ - w i₂‖ ^ 2 = (2 * r_mid) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        fin_cases i₁ <;> fin_cases i₂ <;> first | exact (hne rfl).elim | (simp [w, Real.norm_eq_abs, sq_abs]; ring)
      nlinarith [norm_nonneg (w i₁ - w i₂)]
    dsimp only; rw [hdist]; dsimp [r_mid]; linarith
  · have htri := norm_add_le (w i - u_c) u_c; rw [sub_add_cancel, hw_norm i] at htri; dsimp [r_mid] at htri; linarith
  · have ha0_nn : 0 ≤ a_0 := div_nonneg (by norm_num) hrx.le
    have hr_pos : 0 < r := by linarith [hr.1]
    have hrc : |r * c| ≤ r_2 * a_0 := by
      rw [abs_mul, abs_of_pos hr_pos]; exact mul_le_mul hr.2 hc (abs_nonneg c) (by linarith)
    have hrr : |r - r_mid| ≤ (r_2 - r_1) / 2 := abs_le.mpr ⟨by dsimp [r_mid]; linarith [hr.1], by dsimp [r_mid]; linarith [hr.2]⟩
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · rw [mem_closedBall, dist_eq_norm]
      have h1ms : 0 ≤ 1 - s ∧ 1 - s ≤ a_0 ^ 2 := by
        have hle1 : s ≤ 1 := by nlinarith [sq_nonneg c]
        have hcs2 : (1 - s) * (1 + s) ≤ a_0 ^ 2 := by
          have : c ^ 2 ≤ a_0 ^ 2 := by rw [← sq_abs c]; nlinarith [abs_nonneg c]
          nlinarith
        exact ⟨by linarith, by nlinarith⟩
      have hy : |r * s - r_mid| ≤ (r_2 - r_1) / 2 + r_2 * a_0 ^ 2 := by
        have hEq : r * s - r_mid = (r - r_mid) - r * (1 - s) := by ring
        rw [hEq]; have htri := abs_sub (r - r_mid) (r * (1 - s))
        rw [abs_of_nonneg (mul_nonneg hr_pos.le h1ms.1)] at htri
        nlinarith [mul_le_mul hr.2 h1ms.2 h1ms.1 (by linarith)]
      exact (hnorm_l1 _).trans (by
        change |r * c - 0| + |r * s - r_mid| ≤ r_bad
        rw [sub_zero]; dsimp [a_0] at hrc hy; linarith)
    · rw [mem_closedBall, dist_eq_norm]
      have h1ps : 0 ≤ 1 + s ∧ 1 + s ≤ a_0 ^ 2 := by
        have hge1 : -1 ≤ s := by nlinarith [sq_nonneg c]
        have hcs2 : (1 + s) * (1 - s) ≤ a_0 ^ 2 := by
          have : c ^ 2 ≤ a_0 ^ 2 := by rw [← sq_abs c]; nlinarith [abs_nonneg c]
          nlinarith
        exact ⟨by linarith, by nlinarith⟩
      have hy : |r * s + r_mid| ≤ (r_2 - r_1) / 2 + r_2 * a_0 ^ 2 := by
        have hEq : r * s + r_mid = -(r - r_mid) + r * (1 + s) := by ring
        rw [hEq]; have htri := abs_add_le (-(r - r_mid)) (r * (1 + s))
        rw [abs_neg, abs_of_nonneg (mul_nonneg hr_pos.le h1ps.1)] at htri
        nlinarith [mul_le_mul hr.2 h1ps.2 h1ps.1 (by linarith)]
      exact (hnorm_l1 _).trans (by
        change |r * c - 0| + |r * s - -r_mid| ≤ r_bad
        rw [sub_zero, sub_neg_eq_add]; dsimp [a_0] at hrc hy; linarith)

end NeckWallTwoBalls

section GroupA0BHelpers

def swA0BSwap13 : SmoothEucDiffeo 4 where
  toEquiv :=
    { toFun := fun z => WithLp.toLp 2 ![z 0, z 3, z 2, z 1]
      invFun := fun z => WithLp.toLp 2 ![z 0, z 3, z 2, z 1]
      left_inv := fun z => by ext i; fin_cases i <;> rfl
      right_inv := fun z => by ext i; fin_cases i <;> rfl }
  contDiff_toFun :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff)
  contDiff_invFun :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff)

lemma swA0B_col_sq {u : Euc 2} {ρ sgn : ℝ} (hρ : 0 < ρ)
    (hgt : (17 / 16) * ρ < ‖u - WithLp.toLp 2 ![sgn * (9 / 2) * ρ, 0]‖) :
    (17 / 16 : ℝ) ^ 2 < (9 * (u 0 / (9 * ρ) - sgn * (1 / 2))) ^ 2 + (9 * (u 1 / (9 * ρ))) ^ 2 := by
  have h := EuclideanSpace.norm_sq_eq (u - WithLp.toLp 2 ![sgn * (9 / 2) * ρ, 0]); rw [Fin.sum_univ_two] at h
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, Real.norm_eq_abs, sq_abs] at h
  have hlt : ((17 / 16) * ρ) ^ 2 < (u 0 - sgn * (9 / 2) * ρ) ^ 2 + (u 1) ^ 2 := by
    nlinarith [norm_nonneg (u - WithLp.toLp 2 ![sgn * (9 / 2) * ρ, 0])]
  rw [show (9 * (u 0 / (9 * ρ) - sgn * (1 / 2))) ^ 2 + (9 * (u 1 / (9 * ρ))) ^ 2 =
    ((u 0 - sgn * (9 / 2) * ρ) ^ 2 + (u 1) ^ 2) / ρ ^ 2 by field_simp [hρ.ne'],
    lt_div_iff₀ (sq_pos_of_pos hρ)]
  linarith

lemma swA0B_isOpen_box (a b c d : ℝ) :
    IsOpen {z : Euc4 | |z 0| < a ∧ |z 1| < b ∧ |z 2| < c ∧ |z 3| < d} := by
  have hpC (k : Fin 4) : Continuous (fun z : Euc4 => |z k|) := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.abs
  exact (isOpen_lt (hpC 0) continuous_const).inter ((isOpen_lt (hpC 1) continuous_const).inter
    ((isOpen_lt (hpC 2) continuous_const).inter (isOpen_lt (hpC 3) continuous_const)))

lemma swA0B_isCompact_box {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    IsCompact {z : Euc4 | |z 0| ≤ a ∧ |z 1| ≤ b ∧ |z 2| ≤ c ∧ |z 3| ≤ d} := by
  have hpC (k : Fin 4) : Continuous (fun z : Euc4 => |z k|) := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.abs
  have hcl : IsClosed {z : Euc4 | |z 0| ≤ a ∧ |z 1| ≤ b ∧ |z 2| ≤ c ∧ |z 3| ≤ d} :=
    (isClosed_le (hpC 0) continuous_const).inter ((isClosed_le (hpC 1) continuous_const).inter
      ((isClosed_le (hpC 2) continuous_const).inter (isClosed_le (hpC 3) continuous_const)))
  refine (isCompact_closedBall (0 : Euc4) (a + b + c + d + 1)).of_isClosed_subset hcl fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
  have h0 : (z 0) ^ 2 ≤ a ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0), hz.1]
  have h1 : (z 1) ^ 2 ≤ b ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1]
  have h2 : (z 2) ^ 2 ≤ c ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2), hz.2.2.1]
  have h3 : (z 3) ^ 2 ≤ d ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3), hz.2.2.2]
  nlinarith [norm_nonneg z]

end GroupA0BHelpers

#print axioms Poincare4DModern.Core.swFinalGroupA0B_centered_coord1_stretch_euc4
#print axioms Poincare4DModern.Core.swFinalGroupA0B_neckWall_twoClosedBalls

end Poincare4DModern.Core
