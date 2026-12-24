import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4Prop16_2Realization4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushDownAndTube4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Explicit Euclidean Basis-A Cap and Embedded Height-1 / Height-2 Model Gropes (Helper Lane A3)

Complements `BKKPR15_16Stage4Prop16_2Realization4D` (which constructed only the B cap
`exists_euclidean_framed_basisB_cap_ball_two`) by constructing:

1. **`exists_euclidean_framed_basisA_cap_ball_two_A3`**:
   An explicit global `C^∞` embedded framed `SmoothCap4D` for `torusBasisAMap` inside
   `Metric.ball (0 : Euc4) 2`, whose open framing avoids `modelPuncturedTorus4D` and
   whose entire framing is strictly disjoint from the explicit B cap!
2. **`exists_euclidean_height1_modelGrope_ball_two_A3`**:
   A genuine embedded height-1 `SmoothModelGrope4D b 1` inside `Metric.ball (0 : Euc4) 2`
   with genus 1, `torusMap 0 = id`, embedded caps `C_A` and `C_B`, empty double points,
   and `Disjoint (Set.range C_A.disc.framing) (Set.range C_B.disc.framing)`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section EuclideanBasisA

private def basisAAlpha (q t : ℝ) : ℝ :=
  (9 / 4 - q) + ((Real.cos t - 1) / 4) * q - (1 / 2) * Real.sin t * (1 - q)

private def basisABeta (q t : ℝ) : ℝ :=
  (7 / 4 - (3 / 4) * q) + (Real.sin t / 4) * (2 * q - 1)

private def basisAFramedMap (z : Euc4) : Euc4 :=
  let u := euc4FstCLM z
  let a := euc4SndCLM z 0 / 8
  let t := euc4SndCLM z 1 / 8
  let q := ‖u‖ ^ 2
  euc2ProdToEuc4 (basisAAlpha q t • u, basisABeta q t • rotAngle2D a torusAntiE0)

private lemma basisA_angle_bounds {t : ℝ} (ht : |t| ≤ 1 / 8) :
    |Real.sin t| ≤ 1 / 8 ∧ 127 / 128 ≤ Real.cos t ∧ Real.cos t ≤ 1 := by
  have hs : |Real.sin t| ≤ 1 / 8 := (Real.abs_sin_le_abs (x := t)).trans ht
  have ht2 : t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  exact ⟨hs, by linarith [Real.one_sub_sq_div_two_le_cos (x := t)], Real.cos_le_one t⟩

private lemma basisA_handle_angle (p : StandardHandle) (i : Fin 2) :
    |(p.2 : Euc2) i / 8| ≤ 1 / 8 := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  exact div_le_div_of_nonneg_right
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc2) i).trans
      (mem_closedBall_zero_iff.mp p.2.2)) (by norm_num)

private lemma basisAAlpha_gt_one {q t : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht : |t| ≤ 1 / 8) :
    (1 : ℝ) < basisAAlpha q t := by
  obtain ⟨hs, hc, _⟩ := basisA_angle_bounds ht
  have hs' := abs_le.mp hs
  unfold basisAAlpha
  nlinarith

private lemma basisABeta_ge {q t : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht : |t| ≤ 1 / 8) :
    (31 / 32 : ℝ) ≤ basisABeta q t := by
  obtain ⟨hs, _, _⟩ := basisA_angle_bounds ht
  have hs' := abs_le.mp hs
  unfold basisABeta
  nlinarith

private lemma basisA_factor_norms (p : StandardHandle) :
    let q := ‖(p.1 : Euc2)‖ ^ 2
    let t := (p.2 : Euc2) 1 / 8
    let z := basisAFramedMap (handleToEuc4 p)
    ‖(euc4ToEuc2Prod z).1‖ = basisAAlpha q t * ‖(p.1 : Euc2)‖ ∧
    ‖(euc4ToEuc2Prod z).2‖ = basisABeta q t := by
  have hq0 : 0 ≤ ‖(p.1 : Euc2)‖ ^ 2 := sq_nonneg _
  have hq1 : ‖(p.1 : Euc2)‖ ^ 2 ≤ 1 := by
    have h := mem_closedBall_zero_iff.mp p.1.2
    nlinarith [norm_nonneg (p.1 : Euc2)]
  have ht := basisA_handle_angle p 1
  have hα : 0 < basisAAlpha (‖(p.1 : Euc2)‖ ^ 2) ((p.2 : Euc2) 1 / 8) :=
    lt_trans zero_lt_one (basisAAlpha_gt_one hq0 hq1 ht)
  have hβ : 0 < basisABeta (‖(p.1 : Euc2)‖ ^ 2) ((p.2 : Euc2) 1 / 8) :=
    lt_of_lt_of_le (by norm_num) (basisABeta_ge hq0 hq1 ht)
  simp only [basisAFramedMap, handleToEuc4, euc4FstCLM, euc4SndCLM,
    LinearMap.coe_toContinuousLinearMap, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
    abs_of_pos hα, abs_of_pos hβ, norm_rotAngle2D, norm_torusAntiE0, mul_one, and_self]

private lemma basisA_smooth : ContDiff ℝ ∞ basisAFramedMap := by
  let a : Euc4 → ℝ := fun z => euc4SndCLM z 0 / 8
  let t : Euc4 → ℝ := fun z => euc4SndCLM z 1 / 8
  let q : Euc4 → ℝ := fun z => ‖euc4FstCLM z‖ ^ 2
  have ha : ContDiff ℝ ∞ a :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).div_const _
  have ht : ContDiff ℝ ∞ t :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).div_const _
  have hq : ContDiff ℝ ∞ q := (contDiff_norm_sq ℝ).comp euc4FstCLM.contDiff
  have hα : ContDiff ℝ ∞ (fun z => basisAAlpha (q z) (t z)) := by
    unfold basisAAlpha
    exact ((contDiff_const.sub hq).add
      ((((Real.contDiff_cos.comp ht).sub contDiff_const).div_const _).mul hq)).sub
      ((contDiff_const.mul (Real.contDiff_sin.comp ht)).mul (contDiff_const.sub hq))
  have hβ : ContDiff ℝ ∞ (fun z => basisABeta (q z) (t z)) := by
    unfold basisABeta
    exact (contDiff_const.sub (contDiff_const.mul hq)).add
      (((Real.contDiff_sin.comp ht).div_const _).mul ((contDiff_const.mul hq).sub contDiff_const))
  have hN : ContDiff ℝ ∞ (fun z => rotAngle2D (a z) torusAntiE0) := by
    simp only [rotAngle2D_torusAntiE0]
    apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact (Real.contDiff_cos.comp ha).neg
    · exact (Real.contDiff_sin.comp ha).neg
  exact euc2ProdToEuc4CLM.contDiff.comp
    ((hα.smul euc4FstCLM.contDiff).prodMk (hβ.smul hN))

private def basisADr1Ds (q t : ℝ) : ℝ :=
  (9 / 4 - 3 * q) + ((Real.cos t - 1) / 4) * (3 * q) - (1 / 2) * Real.sin t * (1 - 3 * q)

private def basisADr1DtDivS (q t : ℝ) : ℝ :=
  -(Real.sin t / 4) * q - (1 / 2) * Real.cos t * (1 - q)

private def basisADr2DsDivS (t : ℝ) : ℝ :=
  -(3 / 2) + Real.sin t

private def basisADr2Dt (q t : ℝ) : ℝ :=
  (Real.cos t / 4) * (2 * q - 1)

private def basisADet (q t : ℝ) : ℝ :=
  basisADr1Ds q t * basisADr2Dt q t - q * basisADr1DtDivS q t * basisADr2DsDivS t

private lemma basisADet_neg {q t : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht : |t| ≤ 1 / 8) :
    basisADet q t ≤ -(1 / 32 : ℝ) := by
  obtain ⟨hs, hc, hc1⟩ := basisA_angle_bounds ht
  set c := Real.cos t
  set σ := Real.sin t
  set dc := c - 1
  have hdc_abs : |dc| ≤ 1 / 128 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hσ_abs : |σ| ≤ 1 / 8 := hs
  have hc_abs : |c| ≤ 1 := abs_le.mpr ⟨by linarith, hc1⟩
  have h2q_abs : |2 * q - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h94_abs : |9 / 4 - 3 * q| ≤ 9 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h13q_abs : |1 - 3 * q| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h32σ_abs : |-(3 / 2 : ℝ) + σ| ≤ 13 / 8 :=
    abs_le.mpr ⟨by linarith [(abs_le.mp hσ_abs).1], by linarith [(abs_le.mp hσ_abs).2]⟩
  have hq1q : 0 ≤ q * (1 - q) ∧ q * (1 - q) ≤ 1 / 4 :=
    ⟨mul_nonneg hq0 (by linarith), by nlinarith [sq_nonneg (q - 1 / 2)]⟩
  have hb1 : |dc * (2 * q - 1) * (9 / 4 - 3 * q)| ≤ 9 / 512 := by
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul hdc_abs h2q_abs (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul h1 h94_abs (abs_nonneg _) (by norm_num)
    linarith
  have hb2 : |c * (2 * q - 1) * (dc / 4 * (3 * q))| ≤ 3 / 512 := by
    rw [abs_mul, abs_mul, abs_mul, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_nonneg hq0]
    have h1 := mul_le_mul hc_abs h2q_abs (abs_nonneg _) (by norm_num)
    have h2 : |dc| / 4 * (3 * q) ≤ 3 / 512 := by nlinarith
    have h3 := mul_le_mul h1 h2 (by positivity) (by norm_num)
    linarith
  have hb3 : |c * (2 * q - 1) * ((1 / 2 : ℝ) * σ * (1 - 3 * q))| ≤ 1 / 8 := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h1 := mul_le_mul hc_abs h2q_abs (abs_nonneg _) (by norm_num)
    have h2 : (1 / 2 : ℝ) * |σ| * |1 - 3 * q| ≤ 1 / 8 := by nlinarith [abs_nonneg σ, abs_nonneg (1 - 3 * q)]
    have h3 := mul_le_mul h1 h2 (by positivity) (by norm_num)
    linarith
  have hb4 : |q * (σ * q) * (-(3 / 2 : ℝ) + σ)| ≤ 13 / 64 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hq0]
    have h1 : q * (|σ| * q) ≤ 1 / 8 := by nlinarith [abs_nonneg σ]
    have h2 := mul_le_mul h1 h32σ_abs (abs_nonneg _) (by norm_num)
    linarith
  have hb5 : |q * (2 * dc * (1 - q)) * (-(3 / 2 : ℝ) + σ)| ≤ 13 / 2048 := by
    have hrew : q * (2 * dc * (1 - q)) = 2 * (q * (1 - q)) * dc := by ring
    rw [hrew, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg hq1q.1]
    have h1 : 2 * (q * (1 - q)) * |dc| ≤ 1 / 256 := by nlinarith [abs_nonneg dc]
    have h2 := mul_le_mul h1 h32σ_abs (abs_nonneg _) (by norm_num)
    linarith
  have hb6 : |q * (2 * (1 - q)) * σ| ≤ 1 / 16 := by
    have hrew : q * (2 * (1 - q)) * σ = 2 * (q * (1 - q)) * σ := by ring
    rw [hrew, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg hq1q.1]
    have h1 : 2 * (q * (1 - q)) ≤ 1 / 2 := by nlinarith
    have h2 := mul_le_mul h1 hσ_abs (abs_nonneg _) (by norm_num)
    linarith
  have hsplit : 4 * basisADet q t =
      (-3 * (q - 3 / 4) ^ 2 - 9 / 16) +
      dc * (2 * q - 1) * (9 / 4 - 3 * q) +
      c * (2 * q - 1) * (dc / 4 * (3 * q)) -
      c * (2 * q - 1) * ((1 / 2 : ℝ) * σ * (1 - 3 * q)) +
      q * (σ * q) * (-(3 / 2 : ℝ) + σ) +
      q * (2 * dc * (1 - q)) * (-(3 / 2 : ℝ) + σ) +
      q * (2 * (1 - q)) * σ := by
    unfold basisADet basisADr1Ds basisADr1DtDivS basisADr2DsDivS basisADr2Dt
    dsimp only [c, σ, dc]
    ring
  have hmain : -3 * (q - 3 / 4) ^ 2 - 9 / 16 ≤ -(9 / 16 : ℝ) := by
    nlinarith [sq_nonneg (q - 3 / 4)]
  linarith [hsplit, hmain, (abs_le.mp hb1).2, (abs_le.mp hb2).2, (abs_le.mp hb3).1,
    (abs_le.mp hb4).2, (abs_le.mp hb5).2, (abs_le.mp hb6).2]

private lemma basisA_handle_agrees (p : attachingRegion) :
    basisAFramedMap (handleToEuc4 p.1) = torusBasisAMap p := by
  have hu : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hq : ‖(p.1.1 : Euc2)‖ ^ 2 = 1 := by rw [hu]; norm_num
  unfold basisAFramedMap torusBasisAMap torusThickMap
  simp only [handleToEuc4, euc4FstCLM, euc4SndCLM,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4, hq, basisAAlpha, basisABeta]
  congr 2
  · congr 1
    simp only [rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp]
    ring
  · congr 1
    · simp only [rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp]
      ring
    · congr 1; ring

private lemma basisA_strictAnti_level {c t₁ t₂ q₁ q₂ : ℝ}
    (ht₁ : |t₁| ≤ 1 / 8) (ht₂ : |t₂| ≤ 1 / 8) (hlt : t₁ < t₂)
    (hq₁0 : 0 < q₁) (hq₁1 : q₁ ≤ 1) (hq₂0 : 0 < q₂) (hq₂1 : q₂ ≤ 1)
    (hc₁ : basisABeta q₁ t₁ = c) (hc₂ : basisABeta q₂ t₂ = c) :
    Real.sqrt q₂ * basisAAlpha q₂ t₂ < Real.sqrt q₁ * basisAAlpha q₁ t₁ := by
  let Q : ℝ → ℝ := fun t => (7 / 4 - Real.sin t / 4 - c) / (3 / 4 - Real.sin t / 2)
  have hden_pos : ∀ t ∈ Icc t₁ t₂, (0 : ℝ) < 3 / 4 - Real.sin t / 2 := fun t ht => by
    have htab : |t| ≤ 1 / 8 := abs_le.mpr ⟨by linarith [(abs_le.mp ht₁).1, ht.1],
      by linarith [(abs_le.mp ht₂).2, ht.2]⟩
    have hs := (basisA_angle_bounds htab).1
    linarith [(abs_le.mp hs).2]
  have hQ_eq : ∀ {q t : ℝ}, |t| ≤ 1 / 8 → basisABeta q t = c → Q t = q := fun {q t} ht hbc => by
    have hs := (basisA_angle_bounds ht).1
    have hden : (3 / 4 : ℝ) - Real.sin t / 2 ≠ 0 := by linarith [(abs_le.mp hs).2]
    unfold Q
    rw [div_eq_iff hden]
    unfold basisABeta at hbc
    linarith
  have hQt₁ : Q t₁ = q₁ := hQ_eq ht₁ hc₁
  have hQt₂ : Q t₂ = q₂ := hQ_eq ht₂ hc₂
  have hQ_deriv : ∀ t ∈ Icc t₁ t₂,
      HasDerivAt Q (Real.cos t * (11 / 16 - c / 2) / (3 / 4 - Real.sin t / 2) ^ 2) t := fun t ht => by
    have hnum : HasDerivAt (fun x => 7 / 4 - Real.sin x / 4 - c) (-(Real.cos t / 4)) t := by
      have h1 := ((Real.hasDerivAt_sin t).div_const 4).const_sub (7 / 4 : ℝ)
      simpa using h1.sub_const c
    have hden : HasDerivAt (fun x => 3 / 4 - Real.sin x / 2) (-(Real.cos t / 2)) t := by
      simpa using ((Real.hasDerivAt_sin t).div_const 2).const_sub (3 / 4 : ℝ)
    convert hnum.div hden (hden_pos t ht).ne' using 1
    ring
  have hQ_cont : ContinuousOn Q (Icc t₁ t₂) := fun t ht =>
    (hQ_deriv t ht).continuousAt.continuousWithinAt
  have hQ_bounds : ∀ t ∈ Icc t₁ t₂, 0 < Q t ∧ Q t ≤ 1 := fun t ht => by
    have hcos_pos : ∀ x ∈ interior (Icc t₁ t₂), 0 < Real.cos x := fun x hx => by
      have hx' := interior_subset hx
      have hxab : |x| ≤ 1 / 8 := abs_le.mpr ⟨by linarith [(abs_le.mp ht₁).1, hx'.1],
        by linarith [(abs_le.mp ht₂).2, hx'.2]⟩
      linarith [(basisA_angle_bounds hxab).2.1]
    rcases le_total (0 : ℝ) (11 / 16 - c / 2) with hge | hle
    · have hmono : MonotoneOn Q (Icc t₁ t₂) :=
        monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂) hQ_cont
          (fun x hx => (hQ_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hQ_deriv x (interior_subset hx)).deriv]
            exact div_nonneg (mul_nonneg (hcos_pos x hx).le hge) (sq_nonneg _))
      have hlo := hmono ⟨le_rfl, hlt.le⟩ ht ht.1
      have hhi := hmono ht ⟨hlt.le, le_rfl⟩ ht.2
      rw [hQt₁] at hlo; rw [hQt₂] at hhi
      exact ⟨lt_of_lt_of_le hq₁0 hlo, hhi.trans hq₂1⟩
    · have hanti : AntitoneOn Q (Icc t₁ t₂) :=
        antitoneOn_of_deriv_nonpos (convex_Icc t₁ t₂) hQ_cont
          (fun x hx => (hQ_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hQ_deriv x (interior_subset hx)).deriv]
            exact div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (hcos_pos x hx).le hle) (sq_nonneg _))
      have hhi := hanti ⟨le_rfl, hlt.le⟩ ht ht.1
      have hlo := hanti ht ⟨hlt.le, le_rfl⟩ ht.2
      rw [hQt₁] at hhi; rw [hQt₂] at hlo
      exact ⟨lt_of_lt_of_le hq₂0 hlo, hhi.trans hq₁1⟩
  let g : ℝ → ℝ := fun t => Real.sqrt (Q t) * basisAAlpha (Q t) t
  have hg_deriv : ∀ t ∈ Icc t₁ t₂,
      HasDerivAt g ((-basisADet (Q t) t) / (Real.sqrt (Q t) * basisADr2DsDivS t)) t := fun t ht => by
    have hQp := (hQ_bounds t ht).1
    have hsq_pos : 0 < Real.sqrt (Q t) := Real.sqrt_pos.mpr hQp
    have hdQ := hQ_deriv t ht
    have hds : HasDerivAt (fun x => Real.sqrt (Q x))
        ((Real.cos t * (11 / 16 - c / 2) / (3 / 4 - Real.sin t / 2) ^ 2) / (2 * Real.sqrt (Q t))) t := by
      have h1 := (Real.hasDerivAt_sqrt hQp.ne').comp t hdQ
      have hval : 1 / (2 * Real.sqrt (Q t)) * (Real.cos t * (11 / 16 - c / 2) / (3 / 4 - Real.sin t / 2) ^ 2) =
          (Real.cos t * (11 / 16 - c / 2) / (3 / 4 - Real.sin t / 2) ^ 2) / (2 * Real.sqrt (Q t)) := by
        ring
      rw [← hval]
      exact h1
    have hdα : HasDerivAt (fun x => basisAAlpha (Q x) x)
        ((-1 + (Real.cos t - 1) / 4 + Real.sin t / 2) *
          (Real.cos t * (11 / 16 - c / 2) / (3 / 4 - Real.sin t / 2) ^ 2) +
          basisADr1DtDivS (Q t) t) t := by
      unfold basisAAlpha
      have h1 : HasDerivAt (fun x => 9 / 4 - Q x)
          (-(Real.cos t * (11 / 16 - c / 2) / (3 / 4 - Real.sin t / 2) ^ 2)) t := hdQ.const_sub _
      have h2 : HasDerivAt (fun x => (Real.cos x - 1) / 4 * Q x)
          ((-(Real.sin t) / 4) * Q t + (Real.cos t - 1) / 4 *
            (Real.cos t * (11 / 16 - c / 2) / (3 / 4 - Real.sin t / 2) ^ 2)) t := by
        have hc' : HasDerivAt (fun x => (Real.cos x - 1) / 4) (-(Real.sin t) / 4) t := by
          simpa using ((Real.hasDerivAt_cos t).sub_const 1).div_const 4
        exact hc'.mul hdQ
      have h3 : HasDerivAt (fun x => 1 / 2 * Real.sin x * (1 - Q x))
          ((1 / 2 * Real.cos t) * (1 - Q t) + 1 / 2 * Real.sin t *
            (-(Real.cos t * (11 / 16 - c / 2) / (3 / 4 - Real.sin t / 2) ^ 2))) t := by
        have hs' : HasDerivAt (fun x => 1 / 2 * Real.sin x) (1 / 2 * Real.cos t) t :=
          (Real.hasDerivAt_sin t).const_mul (1 / 2)
        exact hs'.mul (hdQ.const_sub 1)
      convert (h1.add h2).sub h3 using 1
      unfold basisADr1DtDivS
      ring
    have hprod := hds.mul hdα
    convert hprod using 1
    have hden_ne : (3 / 4 : ℝ) - Real.sin t / 2 ≠ 0 := (hden_pos t ht).ne'
    have hds2_ne : basisADr2DsDivS t ≠ 0 := by
      unfold basisADr2DsDivS
      linarith [hden_pos t ht]
    have hQdef : (3 / 4 - Real.sin t / 2) * Q t = 7 / 4 - Real.sin t / 4 - c := by
      unfold Q
      exact mul_div_cancel₀ _ hden_ne
    have h11 : 11 / 16 - c / 2 = (1 / 4) * (2 * Q t - 1) * (3 / 4 - Real.sin t / 2) := by
      linarith
    have hQsq : Real.sqrt (Q t) ^ 2 = Q t := Real.sq_sqrt hQp.le
    unfold basisADet basisADr1Ds basisADr1DtDivS basisADr2DsDivS basisADr2Dt basisAAlpha at *
    rw [h11, show (3 / 4 : ℝ) - Real.sin t / 2 = -(1 / 2) * (-(3 / 2) + Real.sin t) by ring]
    set D : ℝ := -(3 / 2) + Real.sin t
    set S : ℝ := Real.sqrt (Q t)
    have hD : D ≠ 0 := hds2_ne
    have hS : S ≠ 0 := hsq_pos.ne'
    have hSsq : S ^ 2 = Q t := hQsq
    have hsinD : Real.sin t = D + 3 / 2 := by dsimp only [D]; ring
    field_simp [hD, hS]
    rw [hSsq, hsinD]
    ring
  have hanti : StrictAntiOn g (Icc t₁ t₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc t₁ t₂)
      (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    have ht' := interior_subset ht
    rw [(hg_deriv t ht').deriv]
    have htab : |t| ≤ 1 / 8 := abs_le.mpr ⟨by linarith [(abs_le.mp ht₁).1, ht'.1],
      by linarith [(abs_le.mp ht₂).2, ht'.2]⟩
    have hdet := basisADet_neg (hQ_bounds t ht').1.le (hQ_bounds t ht').2 htab
    have hden : Real.sqrt (Q t) * basisADr2DsDivS t < 0 := by
      have hsq : 0 < Real.sqrt (Q t) := Real.sqrt_pos.mpr (hQ_bounds t ht').1
      have hd2 : basisADr2DsDivS t < 0 := by
        unfold basisADr2DsDivS; linarith [hden_pos t ht']
      exact mul_neg_of_pos_of_neg hsq hd2
    exact div_neg_of_pos_of_neg (by linarith) hden
  have hlt_g := hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  simpa only [g, hQt₁, hQt₂] using hlt_g

private lemma basisA_handle_injective : Injective (basisAFramedMap ∘ handleToEuc4) := by
  intro p q h
  have ha_p := basisA_handle_angle p 0
  have ha_q := basisA_handle_angle q 0
  have ht_p := basisA_handle_angle p 1
  have ht_q := basisA_handle_angle q 1
  have hqp0 : 0 ≤ ‖(p.1 : Euc2)‖ ^ 2 := sq_nonneg _
  have hqp1 : ‖(p.1 : Euc2)‖ ^ 2 ≤ 1 := by
    have := mem_closedBall_zero_iff.mp p.1.2; nlinarith [norm_nonneg (p.1 : Euc2)]
  have hqq0 : 0 ≤ ‖(q.1 : Euc2)‖ ^ 2 := sq_nonneg _
  have hqq1 : ‖(q.1 : Euc2)‖ ^ 2 ≤ 1 := by
    have := mem_closedBall_zero_iff.mp q.1.2; nlinarith [norm_nonneg (q.1 : Euc2)]
  have hαp : 0 < basisAAlpha (‖(p.1 : Euc2)‖ ^ 2) ((p.2 : Euc2) 1 / 8) :=
    lt_trans zero_lt_one (basisAAlpha_gt_one hqp0 hqp1 ht_p)
  have hαq : 0 < basisAAlpha (‖(q.1 : Euc2)‖ ^ 2) ((q.2 : Euc2) 1 / 8) :=
    lt_trans zero_lt_one (basisAAlpha_gt_one hqq0 hqq1 ht_q)
  have hβp : 0 < basisABeta (‖(p.1 : Euc2)‖ ^ 2) ((p.2 : Euc2) 1 / 8) :=
    lt_of_lt_of_le (by norm_num) (basisABeta_ge hqp0 hqp1 ht_p)
  have hβq : 0 < basisABeta (‖(q.1 : Euc2)‖ ^ 2) ((q.2 : Euc2) 1 / 8) :=
    lt_of_lt_of_le (by norm_num) (basisABeta_ge hqq0 hqq1 ht_q)
  have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) h
  have h2 := congrArg (fun z => (euc4ToEuc2Prod z).2) h
  have hr1 : basisAAlpha (‖(p.1 : Euc2)‖ ^ 2) ((p.2 : Euc2) 1 / 8) * ‖(p.1 : Euc2)‖ =
      basisAAlpha (‖(q.1 : Euc2)‖ ^ 2) ((q.2 : Euc2) 1 / 8) * ‖(q.1 : Euc2)‖ := by
    have := congrArg norm h1
    simpa only [Function.comp_apply, (basisA_factor_norms p).1, (basisA_factor_norms q).1] using this
  have hr2 : basisABeta (‖(p.1 : Euc2)‖ ^ 2) ((p.2 : Euc2) 1 / 8) =
      basisABeta (‖(q.1 : Euc2)‖ ^ 2) ((q.2 : Euc2) 1 / 8) := by
    have := congrArg norm h2
    simpa only [Function.comp_apply, (basisA_factor_norms p).2, (basisA_factor_norms q).2] using this
  have hrot : rotAngle2D ((p.2 : Euc2) 0 / 8) torusAntiE0 =
      rotAngle2D ((q.2 : Euc2) 0 / 8) torusAntiE0 := by
    simp only [Function.comp_apply, basisAFramedMap, handleToEuc4, euc4FstCLM, euc4SndCLM,
      LinearMap.coe_toContinuousLinearMap, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4] at h2
    rw [hr2] at h2
    exact smul_right_injective Euc2 hβq.ne' h2
  have ha_eq : (p.2 : Euc2) 0 = (q.2 : Euc2) 0 := by
    have hsin : Real.sin ((p.2 : Euc2) 0 / 8) = Real.sin ((q.2 : Euc2) 0 / 8) := by
      have h0 := congrArg (fun v : Euc2 => v 1) hrot
      simp only [rotAngle2D_torusAntiE0, Matrix.cons_val_one, Matrix.cons_val_zero, WithLp.ofLp_toLp] at h0
      linarith
    have harg := congrArg Real.arcsin hsin
    rw [Real.arcsin_sin (by linarith [Real.two_le_pi, (abs_le.mp ha_p).1])
        (by linarith [Real.two_le_pi, (abs_le.mp ha_p).2]),
      Real.arcsin_sin (by linarith [Real.two_le_pi, (abs_le.mp ha_q).1])
        (by linarith [Real.two_le_pi, (abs_le.mp ha_q).2])] at harg
    linarith
  have ht_eq : (p.2 : Euc2) 1 = (q.2 : Euc2) 1 := by
    by_cases hp0 : (p.1 : Euc2) = 0
    · have hq0 : (q.1 : Euc2) = 0 := by
        rw [hp0, norm_zero, mul_zero] at hr1
        exact norm_eq_zero.mp ((mul_eq_zero.mp hr1.symm).resolve_left hαq.ne')
      rw [hp0, hq0, norm_zero] at hr2
      unfold basisABeta at hr2
      have hsin : Real.sin ((p.2 : Euc2) 1 / 8) = Real.sin ((q.2 : Euc2) 1 / 8) := by linarith
      have harg := congrArg Real.arcsin hsin
      rw [Real.arcsin_sin (by linarith [Real.two_le_pi, (abs_le.mp ht_p).1])
          (by linarith [Real.two_le_pi, (abs_le.mp ht_p).2]),
        Real.arcsin_sin (by linarith [Real.two_le_pi, (abs_le.mp ht_q).1])
          (by linarith [Real.two_le_pi, (abs_le.mp ht_q).2])] at harg
      linarith
    · have hq0 : (q.1 : Euc2) ≠ 0 := fun hqz => by
        rw [hqz, norm_zero, mul_zero] at hr1
        exact hp0 (norm_eq_zero.mp ((mul_eq_zero.mp hr1).resolve_left hαp.ne'))
      have hqp_pos : 0 < ‖(p.1 : Euc2)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp0)
      have hqq_pos : 0 < ‖(q.1 : Euc2)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hq0)
      rcases lt_trichotomy ((p.2 : Euc2) 1 / 8) ((q.2 : Euc2) 1 / 8) with hlt | heq | hgt
      · exfalso
        have hst := basisA_strictAnti_level ht_p ht_q hlt hqp_pos hqp1 hqq_pos hqq1 rfl hr2.symm
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hst
        linarith
      · linarith
      · exfalso
        have hst := basisA_strictAnti_level ht_q ht_p hgt hqq_pos hqq1 hqp_pos hqp1 rfl hr2
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hst
        linarith
  have hnorm_eq : ‖(p.1 : Euc2)‖ ^ 2 = ‖(q.1 : Euc2)‖ ^ 2 := by
    have hden : (0 : ℝ) < 3 / 4 - Real.sin ((p.2 : Euc2) 1 / 8) / 2 := by
      linarith [(abs_le.mp (basisA_angle_bounds ht_p).1).2]
    rw [← ht_eq] at hr2
    unfold basisABeta at hr2
    nlinarith
  have hu_eq : (p.1 : Euc2) = (q.1 : Euc2) := by
    simp only [Function.comp_apply, basisAFramedMap, handleToEuc4, euc4FstCLM, euc4SndCLM,
      LinearMap.coe_toContinuousLinearMap, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
    rw [hnorm_eq, ht_eq] at h1
    exact smul_right_injective Euc2 hαq.ne' h1
  refine Prod.ext (Subtype.ext hu_eq) (Subtype.ext ?_)
  ext i
  fin_cases i
  · exact ha_eq
  · exact ht_eq

private lemma basisA_regular (p : StandardHandle) :
    Bijective (fderiv ℝ basisAFramedMap (handleToEuc4 p)) := by
  let z := handleToEuc4 p
  let u : Euc2 := (p.1 : Euc2)
  let a : ℝ := (p.2 : Euc2) 0 / 8
  let t : ℝ := (p.2 : Euc2) 1 / 8
  let q : ℝ := ‖u‖ ^ 2
  have hq0 : 0 ≤ q := sq_nonneg _
  have hq1 : q ≤ 1 := by
    have := mem_closedBall_zero_iff.mp p.1.2; nlinarith [norm_nonneg u]
  have ht : |t| ≤ 1 / 8 := basisA_handle_angle p 1
  have hα_pos : 0 < basisAAlpha q t := lt_trans zero_lt_one (basisAAlpha_gt_one hq0 hq1 ht)
  have hβ_pos : 0 < basisABeta q t := lt_of_lt_of_le (by norm_num) (basisABeta_ge hq0 hq1 ht)
  have hproj (i : Fin 2) (v : Euc2) : EuclideanSpace.proj (𝕜 := ℝ) i v = v i := rfl
  have hF_u : HasFDerivAt (fun w : Euc4 => euc4FstCLM w) euc4FstCLM z := euc4FstCLM.hasFDerivAt
  have hF_a : HasFDerivAt (fun w : Euc4 => euc4SndCLM w 0 / 8)
      ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM)) z := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM).hasFDerivAt (x := z)
    convert h1.const_mul (1 / 8 : ℝ) using 1
    funext w; simp [div_eq_inv_mul]
  have hF_t : HasFDerivAt (fun w : Euc4 => euc4SndCLM w 1 / 8)
      ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)) z := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM).hasFDerivAt (x := z)
    convert h1.const_mul (1 / 8 : ℝ) using 1
    funext w; simp [div_eq_inv_mul]
  have hF_q : HasFDerivAt (fun w : Euc4 => ‖euc4FstCLM w‖ ^ 2)
      (((2 : ℝ) • innerSL ℝ u).comp euc4FstCLM) z := by
    have hsq : HasFDerivAt (fun x : Euc2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
      have h1 := (hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)
      convert h1 using 1
      · funext x; exact (real_inner_self_eq_norm_sq x).symm
      · ext v; simp [real_inner_comm u v, two_mul]
    have hzu : euc4FstCLM z = u := by simp [z, u, handleToEuc4, euc4FstCLM]
    rw [← hzu] at hsq
    exact hsq.comp z hF_u
  have hα_at : HasFDerivAt (fun w : Euc4 => basisAAlpha (‖euc4FstCLM w‖ ^ 2) (euc4SndCLM w 1 / 8))
      ((-1 + (Real.cos t - 1) / 4 + Real.sin t / 2) • (((2 : ℝ) • innerSL ℝ u).comp euc4FstCLM) +
        basisADr1DtDivS q t • ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM))) z := by
    have hzu : euc4FstCLM z = u := by simp [z, u, handleToEuc4, euc4FstCLM]
    have hzt : euc4SndCLM z 1 / 8 = t := by simp [z, t, handleToEuc4, euc4SndCLM]
    have hcos : HasFDerivAt (fun w => Real.cos (euc4SndCLM w 1 / 8))
        ((-Real.sin t) • ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM))) z := by
      have hc := (Real.hasDerivAt_cos t).hasFDerivAt
      rw [← hzt] at hc
      have hcomp := hc.comp z hF_t
      have hL : ContinuousLinearMap.toSpanSingleton ℝ (-Real.sin (euc4SndCLM z 1 / 8)) ∘L
          ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)) =
          (-Real.sin t) • ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)) := by
        ext h; simp [hzt, smul_eq_mul, mul_comm]; ring
      rw [hL] at hcomp; exact hcomp
    have hsin : HasFDerivAt (fun w => Real.sin (euc4SndCLM w 1 / 8))
        ((Real.cos t) • ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM))) z := by
      have hs := (Real.hasDerivAt_sin t).hasFDerivAt
      rw [← hzt] at hs
      have hcomp := hs.comp z hF_t
      have hL : ContinuousLinearMap.toSpanSingleton ℝ (Real.cos (euc4SndCLM z 1 / 8)) ∘L
          ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)) =
          (Real.cos t) • ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)) := by
        ext h; simp [hzt, smul_eq_mul, mul_comm]; ring
      rw [hL] at hcomp; exact hcomp
    have h1 := hF_q.const_sub (9 / 4 : ℝ)
    have h2a : HasFDerivAt (fun w => (Real.cos (euc4SndCLM w 1 / 8) - 1) / 4)
        ((1 / 4 : ℝ) • ((-Real.sin t) • ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)))) z := by
      convert (hcos.sub_const 1).const_mul (1 / 4 : ℝ) using 1
      funext w; simp [div_eq_inv_mul]
    have h2 := h2a.mul hF_q
    have h3 := (hsin.const_mul (1 / 2 : ℝ)).mul (hF_q.const_sub 1)
    have hcomb := (h1.add h2).sub h3
    suffices hL : _ =
        (-1 + (Real.cos t - 1) / 4 + Real.sin t / 2) • (((2 : ℝ) • innerSL ℝ u).comp euc4FstCLM) +
          basisADr1DtDivS q t • ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)) by
      rw [← hL]
      exact hcomb
    ext h
    simp only [hzu, hzt, add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, hproj, smul_eq_mul, basisADr1DtDivS, q]
    ring
  have hβ_at : HasFDerivAt (fun w : Euc4 => basisABeta (‖euc4FstCLM w‖ ^ 2) (euc4SndCLM w 1 / 8))
      ((-(3 / 4) + Real.sin t / 2) • (((2 : ℝ) • innerSL ℝ u).comp euc4FstCLM) +
        basisADr2Dt q t • ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM))) z := by
    have hzu : euc4FstCLM z = u := by simp [z, u, handleToEuc4, euc4FstCLM]
    have hzt : euc4SndCLM z 1 / 8 = t := by simp [z, t, handleToEuc4, euc4SndCLM]
    have hsin : HasFDerivAt (fun w => Real.sin (euc4SndCLM w 1 / 8))
        ((Real.cos t) • ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM))) z := by
      have hs := (Real.hasDerivAt_sin t).hasFDerivAt
      rw [← hzt] at hs
      have hcomp := hs.comp z hF_t
      have hL : ContinuousLinearMap.toSpanSingleton ℝ (Real.cos (euc4SndCLM z 1 / 8)) ∘L
          ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)) =
          (Real.cos t) • ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)) := by
        ext h; simp [hzt, smul_eq_mul, mul_comm]; ring
      rw [hL] at hcomp; exact hcomp
    have h1 := (hF_q.const_mul (3 / 4 : ℝ)).const_sub (7 / 4 : ℝ)
    have h2a : HasFDerivAt (fun w => Real.sin (euc4SndCLM w 1 / 8) / 4)
        ((1 / 4 : ℝ) • ((Real.cos t) • ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)))) z := by
      convert hsin.const_mul (1 / 4 : ℝ) using 1
      funext w; simp [div_eq_inv_mul]
    have h2 := h2a.mul ((hF_q.const_mul 2).sub_const 1)
    have hcomb := h1.add h2
    suffices hL : _ =
        (-(3 / 4) + Real.sin t / 2) • (((2 : ℝ) • innerSL ℝ u).comp euc4FstCLM) +
          basisADr2Dt q t • ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)) by
      rw [← hL]
      exact hcomb
    ext h
    simp only [hzu, hzt, add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, hproj, smul_eq_mul, basisADr2Dt, q]
    ring
  let φ : Euc2 := rotAngle2D a torusAntiE0
  let φ' : Euc2 := WithLp.toLp 2 ![Real.sin a, -Real.cos a]
  have hrot_at : HasFDerivAt (fun w : Euc4 => rotAngle2D (euc4SndCLM w 0 / 8) torusAntiE0)
      (((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM)).smulRight φ') z := by
    have hza : euc4SndCLM z 0 / 8 = a := by simp [z, a, handleToEuc4, euc4SndCLM]
    have hcos : HasFDerivAt (fun w => -Real.cos (euc4SndCLM w 0 / 8))
        ((Real.sin a) • ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM))) z := by
      have hc := (Real.hasDerivAt_cos a).neg.hasFDerivAt
      rw [← hza] at hc
      have hcomp := hc.comp z hF_a
      have hL : ContinuousLinearMap.toSpanSingleton ℝ (- -Real.sin (euc4SndCLM z 0 / 8)) ∘L
          ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM)) =
          (Real.sin a) • ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM)) := by
        ext h; simp [hza, smul_eq_mul, mul_comm]; ring
      rw [hL] at hcomp; exact hcomp
    have hsin : HasFDerivAt (fun w => -Real.sin (euc4SndCLM w 0 / 8))
        ((-Real.cos a) • ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM))) z := by
      have hs := (Real.hasDerivAt_sin a).neg.hasFDerivAt
      rw [← hza] at hs
      have hcomp := hs.comp z hF_a
      have hL : ContinuousLinearMap.toSpanSingleton ℝ (-Real.cos (euc4SndCLM z 0 / 8)) ∘L
          ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM)) =
          (-Real.cos a) • ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM)) := by
        ext h; simp [hza, smul_eq_mul, mul_comm]; ring
      rw [hL] at hcomp; exact hcomp
    have hpi : HasFDerivAt (fun w : Euc4 => fun i : Fin 2 => ![-Real.cos (euc4SndCLM w 0 / 8),
        -Real.sin (euc4SndCLM w 0 / 8)] i)
        (ContinuousLinearMap.pi fun i => match i with
          | 0 => (Real.sin a) • ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM))
          | 1 => (-Real.cos a) • ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM))) z := by
      refine hasFDerivAt_pi.mpr fun i => ?_
      fin_cases i
      · exact hcos
      · exact hsin
    have hcomp := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp z hpi
    convert hcomp using 1
    · funext w; simp only [rotAngle2D_torusAntiE0]; rfl
    · ext h i
      fin_cases i <;> simp [φ', smul_eq_mul, mul_comm]
  have h1_at := hα_at.smul hF_u
  have h2_at := hβ_at.smul hrot_at
  have hF_at : HasFDerivAt basisAFramedMap _ z :=
    euc2ProdToEuc4CLM.hasFDerivAt.comp z (h1_at.prodMk h2_at)
  have hzu : euc4FstCLM z = u := by simp [z, u, handleToEuc4, euc4FstCLM]
  have hza : euc4SndCLM z 0 / 8 = a := by simp [z, a, handleToEuc4, euc4SndCLM]
  have hzt : euc4SndCLM z 1 / 8 = t := by simp [z, t, handleToEuc4, euc4SndCLM]
  have hInj : Injective (fderiv ℝ basisAFramedMap z) := by
    intro h₁ h₂ hh
    rw [← sub_eq_zero]
    let h := h₁ - h₂
    have h0 : fderiv ℝ basisAFramedMap z h = 0 := by
      rw [map_sub, hh, sub_self]
    rw [hF_at.fderiv] at h0
    let hu : Euc2 := euc4FstCLM h
    let ha : ℝ := euc4SndCLM h 0 / 8
    let ht' : ℝ := euc4SndCLM h 1 / 8
    have hclm (x : Euc2 × Euc2) : euc2ProdToEuc4CLM x = euc2ProdToEuc4 x := rfl
    have hzero1 : (euc4ToEuc2Prod 0).1 = 0 := map_zero euc4FstCLM
    have hzero2 : (euc4ToEuc2Prod 0).2 = 0 := map_zero euc4SndCLM
    have hw1 : ((-1 + (Real.cos t - 1) / 4 + Real.sin t / 2) * (2 * @inner ℝ Euc2 _ u hu) +
        basisADr1DtDivS q t * ht') • u + basisAAlpha q t • hu = 0 := by
      have hfst := congrArg (fun w => (euc4ToEuc2Prod w).1) h0
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        smul_apply, add_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hproj,
        hclm, euc4ToEuc2Prod_euc2ProdToEuc4, hzero1, hzu, hzt, smul_eq_mul] at hfst
      rw [add_comm] at hfst
      convert hfst using 2
      congr 1; dsimp only [hu, ht', q]; ring
    have hw2 : ((-(3 / 4) + Real.sin t / 2) * (2 * @inner ℝ Euc2 _ u hu) +
        basisADr2Dt q t * ht') • φ + (basisABeta q t * ha) • φ' = 0 := by
      have hsnd := congrArg (fun w => (euc4ToEuc2Prod w).2) h0
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        smul_apply, add_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hproj,
        hclm, euc4ToEuc2Prod_euc2ProdToEuc4, hzero2, hzu, hza, hzt, smul_eq_mul,
        smul_smul] at hsnd
      rw [add_comm] at hsnd
      convert hsnd using 2
      · congr 1; dsimp only [hu, ht', q]; ring
      · congr 1; dsimp only [ha, q]; ring
    have hφ_orth : @inner ℝ Euc2 _ φ φ' = 0 ∧ @inner ℝ Euc2 _ φ φ = 1 ∧ @inner ℝ Euc2 _ φ' φ' = 1 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
        φ, φ', rotAngle2D_torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcs := Real.cos_sq_add_sin_sq a
      exact ⟨by ring, by nlinarith, by nlinarith⟩
    have hha0 : ha = 0 := by
      have hdot := congrArg (fun w => @inner ℝ Euc2 _ w φ') hw2
      rw [inner_zero_left, inner_add_left, inner_smul_left, inner_smul_left,
        hφ_orth.1, hφ_orth.2.2] at hdot
      simp only [RCLike.conj_to_real, mul_zero, zero_add, mul_one] at hdot
      exact (mul_eq_zero.mp hdot).resolve_left hβ_pos.ne'
    have hcoef2 : (-(3 / 4) + Real.sin t / 2) * (2 * @inner ℝ Euc2 _ u hu) +
        basisADr2Dt q t * ht' = 0 := by
      have hdot := congrArg (fun w => @inner ℝ Euc2 _ w φ) hw2
      have hφ'φ : @inner ℝ Euc2 _ φ' φ = 0 := by rw [real_inner_comm]; exact hφ_orth.1
      rw [inner_zero_left, inner_add_left, inner_smul_left, inner_smul_left,
        hφ_orth.2.1, hφ'φ] at hdot
      simpa only [RCLike.conj_to_real, mul_one, mul_zero, add_zero] using hdot
    have hhu_ht : hu = 0 ∧ ht' = 0 := by
      by_cases hu0 : u = 0
      · have hhu0 : hu = 0 := by
          rw [hu0, smul_zero, zero_add] at hw1
          exact (smul_eq_zero.mp hw1).resolve_left hα_pos.ne'
        have hht0 : ht' = 0 := by
          rw [hu0, inner_zero_left, mul_zero, mul_zero, zero_add] at hcoef2
          have hq0' : q = 0 := by simp [q, hu0]
          have hd2t : basisADr2Dt q t ≠ 0 := by
            rw [hq0']; unfold basisADr2Dt; linarith [(basisA_angle_bounds ht).2.1]
          exact (mul_eq_zero.mp hcoef2).resolve_left hd2t
        exact ⟨hhu0, hht0⟩
      · have hq_pos : 0 < q := sq_pos_of_pos (norm_pos_iff.mpr hu0)
        have hdot_u := congrArg (fun w => @inner ℝ Euc2 _ u w) hw1
        rw [inner_zero_right, inner_add_right, inner_smul_right, inner_smul_right,
          real_inner_self_eq_norm_sq] at hdot_u
        have hcoef1 : basisADr1Ds q t * @inner ℝ Euc2 _ u hu +
            q * basisADr1DtDivS q t * ht' = 0 := by
          have h1 : ((-1 + (Real.cos t - 1) / 4 + Real.sin t / 2) * (2 * @inner ℝ Euc2 _ u hu) +
              basisADr1DtDivS q t * ht') * q + basisAAlpha q t * @inner ℝ Euc2 _ u hu = 0 := hdot_u
          unfold basisADr1Ds
          unfold basisAAlpha at h1
          linarith
        have hcoef2' : basisADr2DsDivS t * @inner ℝ Euc2 _ u hu + basisADr2Dt q t * ht' = 0 := by
          unfold basisADr2DsDivS; linarith
        have hdet_ne : basisADet q t ≠ 0 := (lt_of_le_of_lt (basisADet_neg hq0 hq1 ht) (by norm_num)).ne
        have hdet_inner : basisADet q t * @inner ℝ Euc2 _ u hu = 0 := by
          unfold basisADet
          linear_combination basisADr2Dt q t * hcoef1 - q * basisADr1DtDivS q t * hcoef2'
        have hdet_ht : basisADet q t * ht' = 0 := by
          unfold basisADet
          linear_combination -basisADr2DsDivS t * hcoef1 + basisADr1Ds q t * hcoef2'
        have hinner0 : @inner ℝ Euc2 _ u hu = 0 := (mul_eq_zero.mp hdet_inner).resolve_left hdet_ne
        have hht0 : ht' = 0 := (mul_eq_zero.mp hdet_ht).resolve_left hdet_ne
        rw [hinner0, hht0, mul_zero, mul_zero, mul_zero, add_zero, zero_smul, zero_add] at hw1
        exact ⟨(smul_eq_zero.mp hw1).resolve_left hα_pos.ne', hht0⟩
    have hhv0 : euc4SndCLM h = 0 := by
      have hha0' : euc4SndCLM h 0 / 8 = 0 := hha0
      have hht0' : euc4SndCLM h 1 / 8 = 0 := hhu_ht.2
      ext i; fin_cases i
      · change euc4SndCLM h 0 = 0; linarith
      · change euc4SndCLM h 1 = 0; linarith
    have hpair : euc4ToEuc2Prod h = (0, 0) := Prod.ext hhu_ht.1 hhv0
    have h00 : euc2ProdToEuc4 (0, 0) = 0 := map_zero euc2ProdToEuc4CLM
    simpa only [euc2ProdToEuc4_euc4ToEuc2Prod, h00] using congrArg euc2ProdToEuc4 hpair
  exact ⟨hInj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hInj⟩

lemma torusThickMap_radial_sq_bound_A3 {θ φ v : Euc2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ ≤ 1) :
    (‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ - 1) ^ 2 +
      (‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ - 1) ^ 2 ≤ 1 / 16 := by
  have hp (i : Fin 2) : 0 < 1 + (1 / 4 : ℝ) * v i := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans hv
    linarith [(abs_le.mp h).1]
  have hSq := pow_le_pow_left₀ (norm_nonneg v) hv 2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hSq
  simp only [Real.norm_eq_abs, sq_abs] at hSq
  simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
    abs_of_pos (hp 0), abs_of_pos (hp 1), hθ, hφ, mul_one]
  nlinarith only [hSq]

lemma torus_radial_sq_bound_A3 {z : Euc4} (hz : z ∈ modelPuncturedTorus4D) :
    (‖(euc4ToEuc2Prod z).1‖ - 1) ^ 2 + (‖(euc4ToEuc2Prod z).2‖ - 1) ^ 2 ≤ 1 / 16 := by
  rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, -, rfl⟩
  exact torusThickMap_radial_sq_bound_A3 (mem_sphere_zero_iff_norm.mp θ.2)
    (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)

private lemma basisA_open_radial_gt (p : StandardHandle) (hp : (p.1 : Euc2) ∈ OpenD2) :
    1 / 16 < (‖(euc4ToEuc2Prod (basisAFramedMap (handleToEuc4 p))).1‖ - 1) ^ 2 +
      (‖(euc4ToEuc2Prod (basisAFramedMap (handleToEuc4 p))).2‖ - 1) ^ 2 := by
  by_contra hTor
  push_neg at hTor
  obtain ⟨hR1, hR2⟩ := basisA_factor_norms p
  rw [hR1, hR2] at hTor
  set s := ‖(p.1 : Euc2)‖
  set t := (p.2 : Euc2) 1 / 8
  have hs0 : 0 ≤ s := norm_nonneg _
  have hs1 : s < 1 := mem_ball_zero_iff.mp hp
  have ht := basisA_handle_angle p 1
  obtain ⟨hsin, hcos, hcos1⟩ := basisA_angle_bounds ht
  have hsin' := abs_le.mp hsin
  by_cases h1 : s ≤ 3 / 4
  · have hq : s ^ 2 ≤ 9 / 16 := by nlinarith
    have hr2 : (83 / 64 : ℝ) ≤ basisABeta (s ^ 2) t := by
      unfold basisABeta
      nlinarith
    nlinarith [sq_nonneg (basisAAlpha (s ^ 2) t * s - 1)]
  · push_neg at h1
    by_cases h2 : s ≤ 4 / 5
    · have hq_hi : s ^ 2 ≤ 16 / 25 := by nlinarith
      have hq_lo : 9 / 16 < s ^ 2 := by nlinarith
      have hr2 : (123 / 100 : ℝ) < basisABeta (s ^ 2) t := by
        unfold basisABeta
        nlinarith
      have hr1 : (120 / 100 : ℝ) < basisAAlpha (s ^ 2) t * s := by
        unfold basisAAlpha
        have hpoly : (5 / 4 : ℝ) < s * (9 / 4 - s ^ 2) := by
          have : s * (9 / 4 - s ^ 2) - 5 / 4 = (1 - s) * (s ^ 2 + s - 5 / 4) := by ring
          nlinarith
        have herr : -(1 / 20 : ℝ) < ((Real.cos t - 1) / 4 * s ^ 2 - 1 / 2 * Real.sin t * (1 - s ^ 2)) * s := by
          nlinarith
        nlinarith
      nlinarith
    · push_neg at h2
      let Δ1 : ℝ := basisAAlpha (s ^ 2) t * s - (1 + Real.cos t / 4)
      let Δ2 : ℝ := basisABeta (s ^ 2) t - (1 + Real.sin t / 4)
      have hΔ2 : Δ2 = (1 - s ^ 2) * (3 / 4 - Real.sin t / 2) := by
        dsimp only [Δ2]; unfold basisABeta; ring
      have hΔ1 : Δ1 = (1 - s) * (s ^ 2 + s - 5 / 4 + ((1 - Real.cos t) / 4) * (1 + s + s ^ 2) -
          (s / 2) * (1 + s) * Real.sin t) := by
        dsimp only [Δ1]; unfold basisAAlpha; ring
      have h1ms : 0 < 1 - s ^ 2 := by nlinarith only [hs0, hs1]
      have hΔ2_pos : 0 < Δ2 := by
        rw [hΔ2]; exact mul_pos h1ms (by linarith only [hsin'.2])
      have hΔ2_hi : Δ2 ≤ (13 / 16 : ℝ) * (1 - s ^ 2) := by
        rw [hΔ2]; nlinarith only [h1ms, hsin'.1]
      have hlin : (0 : ℝ) < (Real.cos t / 2) * Δ1 + (Real.sin t / 2) * Δ2 := by
        have hpoly : (19 / 100 : ℝ) < s ^ 2 + s - 5 / 4 := by nlinarith only [h2]
        have hcs_nn : (0 : ℝ) ≤ ((1 - Real.cos t) / 4) * (1 + s + s ^ 2) := by
          nlinarith only [hcos1, hs0]
        by_cases hsp : 0 ≤ Real.sin t
        · have hΔ1_pos : (0 : ℝ) < Δ1 := by
            rw [hΔ1]
            have hst : (s / 2) * (1 + s) * Real.sin t ≤ (1 / 8 : ℝ) := by
              have hsprod : (s / 2) * (1 + s) ≤ 1 := by nlinarith only [hs0, hs1]
              nlinarith only [hsprod, hsp, hsin'.2]
            have hbr : (0 : ℝ) < s ^ 2 + s - 5 / 4 + ((1 - Real.cos t) / 4) * (1 + s + s ^ 2) -
                (s / 2) * (1 + s) * Real.sin t := by linarith only [hpoly, hcs_nn, hst]
            exact mul_pos (by linarith only [hs1]) hbr
          nlinarith only [hcos, hΔ1_pos, hsp, hΔ2_pos]
        · push_neg at hsp
          have hΔ2_le : Δ2 ≤ (13 / 8 : ℝ) * (1 - s) := by
            have hfac : 1 - s ^ 2 = (1 - s) * (1 + s) := by ring
            nlinarith only [hΔ2_hi, hfac, hs1]
          have hΔ1_lo' : (19 / 100 + 72 / 100 * (-Real.sin t)) * (1 - s) < Δ1 := by
            rw [hΔ1, mul_comm (1 - s)]
            have hs72 : (72 / 100 : ℝ) < (s / 2) * (1 + s) := by nlinarith only [h2]
            have hbr : 19 / 100 + 72 / 100 * (-Real.sin t) < s ^ 2 + s - 5 / 4 +
                ((1 - Real.cos t) / 4) * (1 + s + s ^ 2) - (s / 2) * (1 + s) * Real.sin t := by
              nlinarith only [hpoly, hcs_nn, hs72, hsp]
            exact mul_lt_mul_of_pos_right hbr (by linarith only [hs1])
          have h1 : (127 / 256 : ℝ) * ((19 / 100 + 72 / 100 * (-Real.sin t)) * (1 - s)) <
              (Real.cos t / 2) * Δ1 := by
            have hposA : (0 : ℝ) < (19 / 100 + 72 / 100 * (-Real.sin t)) * (1 - s) :=
              mul_pos (by linarith only [hsp]) (by linarith only [hs1])
            nlinarith only [hcos, hΔ1_lo', hposA]
          have h2' : (Real.sin t / 2) * ((13 / 8 : ℝ) * (1 - s)) ≤ (Real.sin t / 2) * Δ2 := by
            nlinarith only [hsp, hΔ2_le]
          have h3 : (0 : ℝ) < ((127 / 256 : ℝ) * (19 / 100 + 72 / 100 * (-Real.sin t)) +
              (Real.sin t / 2) * (13 / 8)) * (1 - s) := by
            have hcoeff : (0 : ℝ) < (127 / 256 : ℝ) * (19 / 100 + 72 / 100 * (-Real.sin t)) +
                (Real.sin t / 2) * (13 / 8) := by linarith only [hsin'.1, hsp]
            exact mul_pos hcoeff (by linarith only [hs1])
          linarith only [h1, h2', h3]
      have hexp : (basisAAlpha (s ^ 2) t * s - 1) ^ 2 + (basisABeta (s ^ 2) t - 1) ^ 2 =
          (Real.cos t ^ 2 + Real.sin t ^ 2) / 16 +
            ((Real.cos t / 2) * Δ1 + (Real.sin t / 2) * Δ2) + Δ1 ^ 2 + Δ2 ^ 2 := by
        dsimp only [Δ1, Δ2]; ring
      rw [hexp, Real.cos_sq_add_sin_sq] at hTor
      nlinarith only [hTor, hlin, sq_nonneg Δ1, sq_nonneg Δ2]

private lemma basisA_handle_mem_ball (p : StandardHandle) :
    basisAFramedMap (handleToEuc4 p) ∈ Metric.ball (0 : Euc4) 2 := by
  obtain ⟨hR1, hR2⟩ := basisA_factor_norms p
  set s := ‖(p.1 : Euc2)‖
  set q := s ^ 2
  set t := (p.2 : Euc2) 1 / 8
  have hs0 : 0 ≤ s := norm_nonneg _
  have hs1 : s ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  have hq0 : 0 ≤ q := sq_nonneg _
  have hq1 : q ≤ 1 := by nlinarith
  have ht := basisA_handle_angle p 1
  obtain ⟨hsin, _, hcos1⟩ := basisA_angle_bounds ht
  have hsin' := abs_le.mp hsin
  have hα_pos : 0 < basisAAlpha q t := lt_trans zero_lt_one (basisAAlpha_gt_one hq0 hq1 ht)
  have hβ_pos : 0 < basisABeta q t := lt_of_lt_of_le (by norm_num) (basisABeta_ge hq0 hq1 ht)
  have hα_le : basisAAlpha q t ≤ 37 / 16 - q := by
    unfold basisAAlpha
    nlinarith
  have hβ_le : basisABeta q t ≤ 57 / 32 - (3 / 4) * q := by
    unfold basisABeta
    nlinarith
  have hr1_sq : (basisAAlpha q t * s) ^ 2 ≤ q * (37 / 16 - q) ^ 2 := by
    have h1 : basisAAlpha q t * s ≤ (37 / 16 - q) * s := mul_le_mul_of_nonneg_right hα_le hs0
    have h2 := pow_le_pow_left₀ (mul_nonneg hα_pos.le hs0) h1 2
    nlinarith
  have hr2_sq : (basisABeta q t) ^ 2 ≤ (57 / 32 - (3 / 4) * q) ^ 2 :=
    pow_le_pow_left₀ hβ_pos.le hβ_le 2
  have hcubic : q * (37 / 16 - q) ^ 2 + (57 / 32 - (3 / 4) * q) ^ 2 < 4 := by
    have hq3 : q ^ 3 ≤ q ^ 2 := by nlinarith only [hq0, hq1]
    have h1 : q * (37 / 16 - q) ^ 2 + (57 / 32 - (3 / 4) * q) ^ 2 =
        q ^ 3 - (65 / 16) * q ^ 2 + (685 / 256) * q + 3249 / 1024 := by ring
    rw [h1]
    nlinarith only [hq3, sq_nonneg (q - 685 / 1568)]
  have hnorm : ‖basisAFramedMap (handleToEuc4 p)‖ ^ 2 =
      ‖(euc4ToEuc2Prod (basisAFramedMap (handleToEuc4 p))).1‖ ^ 2 +
      ‖(euc4ToEuc2Prod (basisAFramedMap (handleToEuc4 p))).2‖ ^ 2 := by
    set z := basisAFramedMap (handleToEuc4 p)
    conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two, euc2ProdToEuc4, mkEuc4,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    ring
  rw [hR1, hR2] at hnorm
  apply mem_ball_zero_iff.mpr
  nlinarith [norm_nonneg (basisAFramedMap (handleToEuc4 p))]

private lemma basisA_disjoint_region_B (p : StandardHandle) :
    1 < ‖(euc4ToEuc2Prod (basisAFramedMap (handleToEuc4 p))).1‖ ∨
    17 / 16 < ‖(euc4ToEuc2Prod (basisAFramedMap (handleToEuc4 p))).2‖ := by
  obtain ⟨hR1, hR2⟩ := basisA_factor_norms p
  rw [hR1, hR2]
  set s := ‖(p.1 : Euc2)‖
  set t := (p.2 : Euc2) 1 / 8
  have hs0 : 0 ≤ s := norm_nonneg _
  have hs1 : s ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  have ht := basisA_handle_angle p 1
  obtain ⟨hsin, hcos, _⟩ := basisA_angle_bounds ht
  have hsin' := abs_le.mp hsin
  by_cases h1 : s ≤ 3 / 4
  · right
    have hq : s ^ 2 ≤ 9 / 16 := by nlinarith
    unfold basisABeta
    nlinarith
  · push_neg at h1
    left
    have hq : s ^ 2 ≤ 1 := by nlinarith
    have hpoly : (5 / 4 : ℝ) ≤ s * (9 / 4 - s ^ 2) := by
      have : s * (9 / 4 - s ^ 2) - 5 / 4 = (1 - s) * (s ^ 2 + s - 5 / 4) := by ring
      nlinarith
    unfold basisAAlpha
    nlinarith

private lemma basisA_open_avoids_torus (p : StandardHandle) (hp : (p.1 : Euc2) ∈ OpenD2) :
    basisAFramedMap (handleToEuc4 p) ∉ modelPuncturedTorus4D :=
  fun hT => not_lt_of_ge (torus_radial_sq_bound_A3 hT) (basisA_open_radial_gt p hp)

private lemma basisA_snd0_lt (p : StandardHandle) :
    (euc4ToEuc2Prod (basisAFramedMap (handleToEuc4 p))).2 0 < -(3 / 4 : ℝ) := by
  have hq0 : 0 ≤ ‖(p.1 : Euc2)‖ ^ 2 := sq_nonneg _
  have hq1 : ‖(p.1 : Euc2)‖ ^ 2 ≤ 1 := by
    have := mem_closedBall_zero_iff.mp p.1.2; nlinarith [norm_nonneg (p.1 : Euc2)]
  have ha := basisA_handle_angle p 0
  have ht := basisA_handle_angle p 1
  have hβ := basisABeta_ge hq0 hq1 ht
  have hcos : 127 / 128 ≤ Real.cos ((p.2 : Euc2) 0 / 8) := (basisA_angle_bounds ha).2.1
  have hval : (euc4ToEuc2Prod (basisAFramedMap (handleToEuc4 p))).2 0 =
      basisABeta (‖(p.1 : Euc2)‖ ^ 2) ((p.2 : Euc2) 1 / 8) * (-Real.cos ((p.2 : Euc2) 0 / 8)) := by
    simp [basisAFramedMap, handleToEuc4, euc4FstCLM, euc4SndCLM, rotAngle2D_torusAntiE0]
  rw [hval]
  nlinarith

/-- **Explicit Embedded Framed Basis-A Cap in `Metric.ball 0 2`**:
Matches `torusBasisAMap` identically, is globally smooth and injective with bijective
derivative everywhere on `StandardHandle`, satisfies the strict radial lower bound
`1/16 < (‖z.1‖ - 1)^2 + (‖z.2‖ - 1)^2` on its open framing, stays inside `Metric.ball 0 2`,
satisfies `z.2 0 < -3/4` everywhere, and satisfies `1 < ‖z.1‖ ∨ 17/16 < ‖z.2‖` making it
strictly disjoint from the explicit B cap! -/
theorem exists_euclidean_framed_basisA_cap_ball_two_A3 :
    ∃ (b : FramedDiskBoundary Euc4 ∅) (C : SmoothCap4D b),
      b.map = torusBasisAMap ∧ Injective C.disc.framing ∧ C.disc.doublePoints = ∅ ∧
      (∀ z ∈ C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2},
        1 / 16 < (‖(euc4ToEuc2Prod z).1‖ - 1) ^ 2 + (‖(euc4ToEuc2Prod z).2‖ - 1) ^ 2) ∧
      Set.range C.disc.framing ⊆ Metric.ball (0 : Euc4) 2 ∧
      (∀ z ∈ Set.range C.disc.framing,
        (1 < ‖(euc4ToEuc2Prod z).1‖ ∨ 17 / 16 < ‖(euc4ToEuc2Prod z).2‖) ∧
        (euc4ToEuc2Prod z).2 0 < -(3 / 4 : ℝ)) := by
  let H : C(StandardHandle, Euc4) := ⟨basisAFramedMap ∘ handleToEuc4,
    basisA_smooth.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  have hInj : Injective H := basisA_handle_injective
  haveI : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  haveI : CompactSpace StandardHandle := inferInstance
  let b : FramedDiskBoundary Euc4 ∅ :=
    ⟨H ∘ Subtype.val, (H.continuous.isClosedEmbedding hInj).isEmbedding.comp IsEmbedding.subtypeVal,
      disjoint_empty _⟩
  let D : CInfFramedDisc b := {
    framing := H
    agrees_boundary := fun _ => rfl
    disjoint_K := disjoint_empty _
    locally_injective := fun _ => ⟨univ, univ_mem, hInj.injOn⟩
    extMap := basisAFramedMap
    contMDiff_extMap := basisA_smooth.contMDiff
    extMap_eq := fun _ => rfl }
  let C : SmoothCap4D b := {
    disc := D
    bij_fderiv := fun p => by
      simpa only [D, chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_comp] using basisA_regular p
    open_disj_bdy := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
      have hpq : q.1 = p := hInj hq
      exact (ne_of_lt (mem_ball_zero_iff.mp hp))
        (hpq ▸ mem_sphere_zero_iff_norm.mp q.2) }
  refine ⟨b, C, funext basisA_handle_agrees, hInj, ?_, ?_, ?_, ?_⟩
  · apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨p, q⟩ hpq
    exact hpq.1 (congrArg Prod.fst (hInj hpq.2))
  · rintro _ ⟨p, hp, rfl⟩
    exact basisA_open_radial_gt p hp
  · rintro _ ⟨p, rfl⟩
    exact basisA_handle_mem_ball p
  · rintro _ ⟨p, rfl⟩
    exact ⟨basisA_disjoint_region_B p, basisA_snd0_lt p⟩

end EuclideanBasisA

section EuclideanBasisB_A3

private def basisBBetaA3 (t : ℝ) : ℝ := 1 - Real.sin t / 4

private def basisBOffsetA3 (t : ℝ) : ℝ :=
  1 - Real.cos t / 4 - basisBBetaA3 t ^ 2 / 4

private def basisBFramedMapA3 (z : Euc4) : Euc4 :=
  let a := euc4SndCLM z 0 / 8
  let t := euc4SndCLM z 1 / 8
  let y := basisBBetaA3 t • euc4FstCLM z
  euc2ProdToEuc4 ((basisBOffsetA3 t + ‖y‖ ^ 2 / 4) • rotAngle2D a torusAntiE0, y)

private lemma basisB_angle_bounds_A3 {t : ℝ} (ht : |t| ≤ 1 / 4) :
    |Real.sin t| ≤ 1 / 4 ∧ 31 / 32 ≤ Real.cos t ∧
    15 / 16 ≤ basisBBetaA3 t ∧ basisBBetaA3 t ≤ 17 / 16 := by
  have hs := (Real.abs_sin_le_abs (x := t)).trans ht
  have ht2 : t ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  exact ⟨hs, by linarith [Real.one_sub_sq_div_two_le_cos (x := t)],
    by unfold basisBBetaA3; linarith [(abs_le.mp hs).2],
    by unfold basisBBetaA3; linarith [(abs_le.mp hs).1]⟩

private lemma basisBOffsetA3_pos {t : ℝ} (ht : |t| ≤ 1 / 4) : 0 < basisBOffsetA3 t := by
  obtain ⟨_, _, hl, hu⟩ := basisB_angle_bounds_A3 ht
  have hsq := pow_le_pow_left₀ (show 0 ≤ basisBBetaA3 t by linarith) hu 2
  unfold basisBOffsetA3; nlinarith only [Real.cos_le_one t, hsq]

private lemma basisBOffsetA3_smooth : ContDiff ℝ ∞ basisBOffsetA3 := by
  unfold basisBOffsetA3 basisBBetaA3; fun_prop

private lemma basisBOffsetA3_deriv (t : ℝ) :
    HasDerivAt basisBOffsetA3 (Real.sin t / 4 + basisBBetaA3 t * Real.cos t / 8) t := by
  have hβ : HasDerivAt basisBBetaA3 (-Real.cos t / 4) t := by
    change HasDerivAt (fun x => 1 - Real.sin x / 4) (-Real.cos t / 4) t
    convert ((Real.hasDerivAt_sin t).div_const 4).const_sub 1 using 1; ring
  have ht := (((Real.hasDerivAt_cos t).div_const 4).const_sub 1).sub ((hβ.pow 2).div_const 4)
  convert ht using 1
  · funext x; simp [basisBOffsetA3, Pi.pow_apply]
  · ring

private lemma basisBOffsetA3_deriv_pos {t : ℝ} (ht : |t| ≤ 1 / 4) :
    0 < Real.sin t / 4 + basisBBetaA3 t * Real.cos t / 8 := by
  obtain ⟨hs, hc, hb, _⟩ := basisB_angle_bounds_A3 ht
  have hm := mul_le_mul hb hc (by norm_num : (0 : ℝ) ≤ 31 / 32) (show 0 ≤ basisBBetaA3 t by linarith)
  linarith only [hm, (abs_le.mp hs).1]

private lemma basisBOffsetA3_strictMono : StrictMonoOn basisBOffsetA3 (Icc (-(1 / 4)) (1 / 4)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) basisBOffsetA3_smooth.continuous.continuousOn
  intro t ht
  rw [(basisBOffsetA3_deriv t).deriv]
  have hh : t ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) := interior_subset ht
  exact basisBOffsetA3_deriv_pos (abs_le.mpr hh)

private lemma basisBFramedMapA3_smooth : ContDiff ℝ ∞ basisBFramedMapA3 := by
  let a : Euc4 → ℝ := fun z => euc4SndCLM z 0 / 8
  let t : Euc4 → ℝ := fun z => euc4SndCLM z 1 / 8
  have ha : ContDiff ℝ ∞ a :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).div_const _
  have ht : ContDiff ℝ ∞ t :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).div_const _
  let Y := fun z => basisBBetaA3 (t z) • euc4FstCLM z
  have hY : ContDiff ℝ ∞ Y :=
    (contDiff_const.sub ((Real.contDiff_sin.comp ht).div_const _)).smul euc4FstCLM.contDiff
  have hN : ContDiff ℝ ∞ fun z => rotAngle2D (a z) torusAntiE0 := by
    simp only [rotAngle2D_torusAntiE0]
    apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
    apply contDiff_pi.mpr; intro i; fin_cases i
    · exact (Real.contDiff_cos.comp ha).neg
    · exact (Real.contDiff_sin.comp ha).neg
  exact euc2ProdToEuc4CLM.contDiff.comp
    ((((basisBOffsetA3_smooth.comp ht).add (((contDiff_norm_sq ℝ).comp hY).div_const _)).smul hN).prodMk hY)

private def basisBReadOffsetA3 (z : Euc4) : ℝ :=
  ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ^ 2 / 4

private def basisBReadAngleA3 (z : Euc4) : ℝ :=
  Real.arcsin (-(euc4FstCLM z 1) / ‖euc4FstCLM z‖)

private lemma basisB_readOffset_A3 (z : Euc4) (ht : |euc4SndCLM z 1 / 8| ≤ 1 / 4) :
    basisBReadOffsetA3 (basisBFramedMapA3 z) = basisBOffsetA3 (euc4SndCLM z 1 / 8) := by
  have hp : 0 < basisBOffsetA3 ((euc4ToEuc2Prod z).2 1 / 8) := basisBOffsetA3_pos ht
  unfold basisBReadOffsetA3 basisBFramedMapA3
  simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_rotAngle2D, norm_torusAntiE0, Real.norm_eq_abs, mul_one]
  rw [abs_of_pos (by positivity : 0 < basisBOffsetA3 ((euc4ToEuc2Prod z).2 1 / 8) +
    (|basisBBetaA3 ((euc4ToEuc2Prod z).2 1 / 8)| * ‖(euc4ToEuc2Prod z).1‖) ^ 2 / 4)]
  ring

private lemma basisB_readAngle_arg_A3 (z : Euc4) (ht : |euc4SndCLM z 1 / 8| ≤ 1 / 4) :
    -(euc4FstCLM (basisBFramedMapA3 z) 1) / ‖euc4FstCLM (basisBFramedMapA3 z)‖ =
      Real.sin (euc4SndCLM z 0 / 8) := by
  have hp : 0 < basisBOffsetA3 ((euc4ToEuc2Prod z).2 1 / 8) := basisBOffsetA3_pos ht
  unfold basisBFramedMapA3
  simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul, rotAngle2D_torusAntiE0,
    Matrix.cons_val_one, Matrix.cons_val_zero, norm_smul, Real.norm_eq_abs]
  have hnorm : ‖(WithLp.toLp 2 ![-Real.cos ((euc4ToEuc2Prod z).2 0 / 8),
      -Real.sin ((euc4ToEuc2Prod z).2 0 / 8)] : Euc2)‖ = 1 := by
    rw [← rotAngle2D_torusAntiE0, norm_rotAngle2D, norm_torusAntiE0]
  have hPos : 0 < basisBOffsetA3 ((euc4ToEuc2Prod z).2 1 / 8) +
      (|basisBBetaA3 ((euc4ToEuc2Prod z).2 1 / 8)| * ‖(euc4ToEuc2Prod z).1‖) ^ 2 / 4 := by positivity
  rw [hnorm, mul_one, abs_of_pos hPos]; field_simp

private lemma basisB_readAngle_A3 (z : Euc4)
    (ha : |euc4SndCLM z 0 / 8| ≤ 1 / 4) (ht : |euc4SndCLM z 1 / 8| ≤ 1 / 4) :
    basisBReadAngleA3 (basisBFramedMapA3 z) = euc4SndCLM z 0 / 8 := by
  rw [basisBReadAngleA3, basisB_readAngle_arg_A3 z ht]
  exact Real.arcsin_sin (by linarith [Real.two_le_pi, (abs_le.mp ha).1])
    (by linarith [Real.two_le_pi, (abs_le.mp ha).2])

private def basisBInverseA3 (g : ℝ → ℝ) (z : Euc4) : Euc4 :=
  let t := g (basisBReadOffsetA3 z)
  euc2ProdToEuc4 ((basisBBetaA3 t)⁻¹ • euc4SndCLM z,
    WithLp.toLp 2 ![8 * basisBReadAngleA3 z, 8 * t])

private lemma basisB_leftInv_at_A3 (g : ℝ → ℝ) (z : Euc4)
    (ha : |euc4SndCLM z 0 / 8| ≤ 1 / 4) (ht : |euc4SndCLM z 1 / 8| ≤ 1 / 4)
    (hg : g (basisBOffsetA3 (euc4SndCLM z 1 / 8)) = euc4SndCLM z 1 / 8) :
    basisBInverseA3 g (basisBFramedMapA3 z) = z := by
  have hβ : basisBBetaA3 (euc4SndCLM z 1 / 8) ≠ 0 := by linarith [(basisB_angle_bounds_A3 ht).2.2.1]
  unfold basisBInverseA3
  simp only [basisB_readOffset_A3 z ht, basisB_readAngle_A3 z ha ht, hg]
  have hY : euc4SndCLM (basisBFramedMapA3 z) = basisBBetaA3 (euc4SndCLM z 1 / 8) • euc4FstCLM z := by
    simp [basisBFramedMapA3, euc4FstCLM, euc4SndCLM]
  rw [hY, smul_smul, inv_mul_cancel₀ hβ, one_smul]
  have he : (WithLp.toLp 2 ![8 * (euc4SndCLM z 0 / 8), 8 * (euc4SndCLM z 1 / 8)] : Euc2) = euc4SndCLM z := by
    ext i; fin_cases i <;> simp <;> ring
  rw [he]; exact euc2ProdToEuc4_euc4ToEuc2Prod z

private lemma basisB_regular_A3 (z : Euc4) (ha : |euc4SndCLM z 0 / 8| < 1 / 4)
    (ht : |euc4SndCLM z 1 / 8| < 1 / 4) : Bijective (fderiv ℝ basisBFramedMapA3 z) := by
  let t := euc4SndCLM z 1 / 8
  have ht0 := (basisBOffsetA3_deriv_pos ht.le).ne'
  have hd := basisBOffsetA3_smooth.contDiffAt.hasStrictDerivAt' (basisBOffsetA3_deriv t) (by simp)
  let g := hd.localInverse _ _ _ ht0
  have hg : ∀ᶠ q in 𝓝 t, g (basisBOffsetA3 q) = q := hd.eventually_left_inverse ht0
  have hcont (i : Fin 2) : Continuous fun q : Euc4 => euc4SndCLM q i / 8 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp euc4SndCLM.continuous).div_const _
  have hEv : basisBInverseA3 g ∘ basisBFramedMapA3 =ᶠ[𝓝 z] id := by
    have hNear : ∀ᶠ q in 𝓝 z, g (basisBOffsetA3 (euc4SndCLM q 1 / 8)) = euc4SndCLM q 1 / 8 :=
      (hcont 1).continuousAt (show {v | g (basisBOffsetA3 v) = v} ∈ 𝓝 t from hg)
    filter_upwards [hNear,
      (isOpen_lt (hcont 0).abs continuous_const).mem_nhds ha,
      (isOpen_lt (hcont 1).abs continuous_const).mem_nhds ht] with q hq hqa hqt
    exact basisB_leftInv_at_A3 g q hqa.le hqt.le hq
  have hX : euc4FstCLM (basisBFramedMapA3 z) ≠ 0 := by
    have hp : 0 < basisBOffsetA3 ((euc4ToEuc2Prod z).2 1 / 8) := basisBOffsetA3_pos ht.le
    have hNorm : 0 < ‖euc4FstCLM (basisBFramedMapA3 z)‖ := by
      simp only [basisBFramedMapA3, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
        norm_rotAngle2D, norm_torusAntiE0, mul_one, Real.norm_eq_abs]
      exact abs_pos.mpr (by positivity : (0 : ℝ) < basisBOffsetA3 ((euc4ToEuc2Prod z).2 1 / 8) +
        (|basisBBetaA3 ((euc4ToEuc2Prod z).2 1 / 8)| * ‖(euc4ToEuc2Prod z).1‖) ^ 2 / 4).ne'
    exact norm_pos_iff.mp hNorm
  let y := basisBFramedMapA3 z
  have hNorm : DifferentiableAt ℝ norm (euc4FstCLM y) :=
    (contDiffAt_norm ℝ hX).differentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)
  have hN := hNorm.comp y euc4FstCLM.differentiableAt
  have hSq : ContDiff ℝ ∞ (fun x : Euc2 => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have hSqAt : DifferentiableAt ℝ (fun x : Euc2 => ‖x‖ ^ 2) (euc4SndCLM y) :=
    hSq.contDiffAt.differentiableAt (by simp)
  have hSqComp : DifferentiableAt ℝ (fun q : Euc4 => ‖euc4SndCLM q‖ ^ 2) y :=
    hSqAt.comp y euc4SndCLM.differentiableAt
  have hOff : DifferentiableAt ℝ basisBReadOffsetA3 y :=
    hN.sub (by simpa only [div_eq_mul_inv] using hSqComp.mul_const ((4 : ℝ)⁻¹))
  have hAng : DifferentiableAt ℝ basisBReadAngleA3 y := by
    have hProj : ContDiff ℝ ∞ (fun q : Euc4 => euc4FstCLM q 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4FstCLM.contDiff
    have hDen : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖euc4FstCLM q‖) y :=
      (contDiffAt_norm ℝ hX).comp y euc4FstCLM.contDiff.contDiffAt
    have hArg := (hProj.contDiffAt.neg.div hDen (norm_ne_zero_iff.mpr hX)).differentiableAt (by simp)
    have hArgVal : -(euc4FstCLM y 1) / ‖euc4FstCLM y‖ ∈ Ioo (-1 : ℝ) 1 := by
      rw [show -(euc4FstCLM y 1) / ‖euc4FstCLM y‖ = Real.sin (euc4SndCLM z 0 / 8) from
        basisB_readAngle_arg_A3 z ht.le]
      have hb := abs_le.mp (basisB_angle_bounds_A3 ha.le).1
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    exact ((Real.contDiffAt_arcsin (n := ∞) (ne_of_gt hArgVal.1) (ne_of_lt hArgVal.2)).differentiableAt
      (by simp)).comp y hArg
  have hgAt : DifferentiableAt ℝ g (basisBReadOffsetA3 y) := by
    rw [show basisBReadOffsetA3 y = basisBOffsetA3 t from basisB_readOffset_A3 z ht.le]
    exact (hd.to_localInverse ht0).hasDerivAt.differentiableAt
  have hgVal : g (basisBReadOffsetA3 y) = t := by
    rw [show basisBReadOffsetA3 y = basisBOffsetA3 t from basisB_readOffset_A3 z ht.le]
    exact Filter.EventuallyEq.eq_of_nhds (show (g ∘ basisBOffsetA3) =ᶠ[𝓝 t] id from hg)
  have hT := hgAt.comp y hOff
  have hBeta : Differentiable ℝ basisBBetaA3 := by unfold basisBBetaA3; fun_prop
  have hB := hBeta.differentiableAt.comp y hT
  have hB' : basisBBetaA3 (g (basisBReadOffsetA3 y)) ≠ 0 := by
    rw [hgVal]; linarith [(basisB_angle_bounds_A3 ht.le).2.2.1]
  have hInv : DifferentiableAt ℝ (basisBInverseA3 g) y := by
    apply euc2ProdToEuc4CLM.differentiableAt.comp
    refine ((hB.inv hB').smul euc4SndCLM.differentiableAt).prodMk ?_
    apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.differentiableAt.comp
    apply differentiableAt_pi.mpr; intro i; fin_cases i
    · exact hAng.const_mul 8
    · exact hT.const_mul 8
  have hFD : DifferentiableAt ℝ basisBFramedMapA3 z :=
    basisBFramedMapA3_smooth.contDiffAt.differentiableAt (by simp)
  have hComp : (fderiv ℝ (basisBInverseA3 g) y).comp (fderiv ℝ basisBFramedMapA3 z) =
      ContinuousLinearMap.id ℝ Euc4 := by
    change (fderiv ℝ (basisBInverseA3 g) (basisBFramedMapA3 z)).comp (fderiv ℝ basisBFramedMapA3 z) = _
    rw [← fderiv_comp z hInv hFD, hEv.fderiv_eq, fderiv_id]
  have hi : Injective (fderiv ℝ basisBFramedMapA3 z) := fun a b hab => by
    have ha := DFunLike.congr_fun hComp a
    have hb := DFunLike.congr_fun hComp b
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [hab] at ha; exact ha.symm.trans hb
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

private lemma basisB_handle_injective_A3 : Injective (basisBFramedMapA3 ∘ handleToEuc4) := by
  intro p q h
  have ht (x : StandardHandle) (i : Fin 2) : |euc4SndCLM (handleToEuc4 x) i / 8| ≤ 1 / 4 := by
    simpa [euc4SndCLM, handleToEuc4] using (basisA_handle_angle x i).trans (by norm_num)
  have hOffset := congrArg basisBReadOffsetA3 h
  change basisBReadOffsetA3 (basisBFramedMapA3 (handleToEuc4 p)) =
    basisBReadOffsetA3 (basisBFramedMapA3 (handleToEuc4 q)) at hOffset
  rw [basisB_readOffset_A3 _ (ht p 1), basisB_readOffset_A3 _ (ht q 1)] at hOffset
  have hT := basisBOffsetA3_strictMono.injOn (abs_le.mp (ht p 1)) (abs_le.mp (ht q 1)) hOffset
  have hAngle := congrArg basisBReadAngleA3 h
  change basisBReadAngleA3 (basisBFramedMapA3 (handleToEuc4 p)) =
    basisBReadAngleA3 (basisBFramedMapA3 (handleToEuc4 q)) at hAngle
  rw [basisB_readAngle_A3 _ (ht p 0) (ht p 1), basisB_readAngle_A3 _ (ht q 0) (ht q 1)] at hAngle
  simp only [euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hT hAngle
  have hY := congrArg (fun z => (euc4ToEuc2Prod z).2) h
  change (euc4ToEuc2Prod (basisBFramedMapA3 (handleToEuc4 p))).2 =
    (euc4ToEuc2Prod (basisBFramedMapA3 (handleToEuc4 q))).2 at hY
  simp only [basisBFramedMapA3, handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, ← hT] at hY
  have hβ : basisBBetaA3 ((p.2 : Euc2) 1 / 8) ≠ 0 := by
    linarith [(basisB_angle_bounds_A3 ((basisA_handle_angle p 1).trans (by norm_num))).2.2.1]
  refine Prod.ext (Subtype.ext (smul_right_injective Euc2 hβ hY)) (Subtype.ext ?_)
  ext i; fin_cases i
  · change (p.2 : Euc2) 0 = (q.2 : Euc2) 0; linarith
  · change (p.2 : Euc2) 1 = (q.2 : Euc2) 1; linarith

private lemma basisB_factor_norms_A3 (p : StandardHandle) :
    let t := (p.2 : Euc2) 1 / 8
    let s := ‖(p.1 : Euc2)‖
    let z := basisBFramedMapA3 (handleToEuc4 p)
    ‖(euc4ToEuc2Prod z).1‖ = 1 - Real.cos t / 4 - basisBBetaA3 t ^ 2 * (1 - s ^ 2) / 4 ∧
    ‖(euc4ToEuc2Prod z).2‖ = basisBBetaA3 t * s := by
  let t := (p.2 : Euc2) 1 / 8
  have ht : |t| ≤ 1 / 4 := (basisA_handle_angle p 1).trans (by norm_num)
  have hB : 0 < basisBBetaA3 t := by linarith [(basisB_angle_bounds_A3 ht).2.2.1]
  have hOff := basisBOffsetA3_pos ht
  simp only [basisBFramedMapA3, handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
    norm_rotAngle2D, norm_torusAntiE0, mul_one]
  rw [show |basisBBetaA3 ((p.2 : Euc2) 1 / 8)| = basisBBetaA3 t from abs_of_pos hB,
    abs_of_pos (by positivity : 0 < basisBOffsetA3 t + (basisBBetaA3 t * ‖(p.1 : Euc2)‖) ^ 2 / 4)]
  constructor
  · unfold basisBOffsetA3; ring
  · rfl

private lemma basisB_open_radial_gt_A3 (p : StandardHandle) (hp : (p.1 : Euc2) ∈ OpenD2) :
    1 / 16 < (‖(euc4ToEuc2Prod (basisBFramedMapA3 (handleToEuc4 p))).1‖ - 1) ^ 2 +
      (‖(euc4ToEuc2Prod (basisBFramedMapA3 (handleToEuc4 p))).2‖ - 1) ^ 2 := by
  by_contra hNorm; push_neg at hNorm
  let t := (p.2 : Euc2) 1 / 8
  let s := ‖(p.1 : Euc2)‖
  let β := basisBBetaA3 t
  have hs : s < 1 := mem_ball_zero_iff.mp hp
  have hs0 : 0 ≤ s := norm_nonneg _
  have ht := basisA_handle_angle p 1
  obtain ⟨_, hc, hb, _⟩ := basisB_angle_bounds_A3 (ht.trans (by norm_num))
  have hb0 : 0 < β := by change 0 < basisBBetaA3 t; linarith
  have hSin : -(1 / 8 : ℝ) ≤ Real.sin t := (abs_le.mp ((Real.abs_sin_le_abs (x := t)).trans ht)).1
  let l := β * (1 - s)
  let d := β * (1 + s) / 4
  have hl : 0 < l := mul_pos hb0 (by linarith)
  have hd : 15 / 64 ≤ d := by
    have hh : β ≤ β * (1 + s) := by nlinarith [mul_nonneg hb0.le hs0]
    dsimp only [d]; linarith
  have hDot : 0 < Real.cos t * d + Real.sin t := by
    have hm := mul_le_mul hc hd (by norm_num : (0 : ℝ) ≤ 15 / 64) (show 0 ≤ Real.cos t by linarith)
    linarith
  obtain ⟨hX, hY⟩ := basisB_factor_norms_A3 p
  rw [hX, hY] at hNorm
  have hX' : 1 - Real.cos t / 4 - β ^ 2 * (1 - s ^ 2) / 4 - 1 = -Real.cos t / 4 - l * d := by
    dsimp [l, d]; ring
  have hY' : β * s - 1 = -Real.sin t / 4 - l := by
    dsimp [β, basisBBetaA3, l]; ring
  change (1 - Real.cos t / 4 - β ^ 2 * (1 - s ^ 2) / 4 - 1) ^ 2 + (β * s - 1) ^ 2 ≤ 1 / 16 at hNorm
  rw [hX', hY'] at hNorm
  have hEq : (-Real.cos t / 4 - l * d) ^ 2 + (-Real.sin t / 4 - l) ^ 2 =
      (Real.cos t ^ 2 + Real.sin t ^ 2) / 16 +
        l * (Real.cos t * d + Real.sin t) / 2 + (l * d) ^ 2 + l ^ 2 := by ring
  rw [hEq, Real.cos_sq_add_sin_sq] at hNorm
  linarith only [hNorm, mul_pos hl hDot, sq_nonneg (l * d), sq_nonneg l]

private lemma basisB_region_bounds_A3 (p : StandardHandle) :
    ‖(euc4ToEuc2Prod (basisBFramedMapA3 (handleToEuc4 p))).1‖ ≤ 1 ∧
    ‖(euc4ToEuc2Prod (basisBFramedMapA3 (handleToEuc4 p))).2‖ ≤ 17 / 16 ∧
    (euc4ToEuc2Prod (basisBFramedMapA3 (handleToEuc4 p))).1 0 < 0 := by
  let t := (p.2 : Euc2) 1 / 8
  let a := (p.2 : Euc2) 0 / 8
  let s := ‖(p.1 : Euc2)‖
  have hS : s ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  have ht : |t| ≤ 1 / 4 := (basisA_handle_angle p 1).trans (by norm_num)
  have ha : |a| ≤ 1 / 4 := (basisA_handle_angle p 0).trans (by norm_num)
  obtain ⟨_, hc, hb, hb'⟩ := basisB_angle_bounds_A3 ht
  obtain ⟨_, hca, _, _⟩ := basisB_angle_bounds_A3 ha
  have hsq := pow_le_pow_left₀ (norm_nonneg (p.1 : Euc2)) hS 2
  obtain ⟨hX, hY⟩ := basisB_factor_norms_A3 p
  refine ⟨?_, ?_, ?_⟩
  · rw [hX]
    have hprod := mul_nonneg (sq_nonneg (basisBBetaA3 t)) (show 0 ≤ 1 - s ^ 2 by linarith)
    linarith
  · rw [hY]
    exact (mul_le_of_le_one_right (show 0 ≤ basisBBetaA3 t by linarith) hS).trans hb'
  · have hOff := basisBOffsetA3_pos ht
    have hval : (euc4ToEuc2Prod (basisBFramedMapA3 (handleToEuc4 p))).1 0 =
        (basisBOffsetA3 t + ‖basisBBetaA3 t • (p.1 : Euc2)‖ ^ 2 / 4) * (-Real.cos a) := by
      simp [basisBFramedMapA3, handleToEuc4, euc4FstCLM, euc4SndCLM, rotAngle2D_torusAntiE0, t, a]
    rw [hval]
    have hpos1 : 0 < basisBOffsetA3 t + ‖basisBBetaA3 t • (p.1 : Euc2)‖ ^ 2 / 4 := by positivity
    nlinarith

theorem exists_euclidean_framed_basisB_cap_radial_ball_two_A3 :
    ∃ (b : FramedDiskBoundary Euc4 ∅) (C : SmoothCap4D b),
      b.map = torusBasisBMap ∧ Injective C.disc.framing ∧ C.disc.doublePoints = ∅ ∧
      (∀ z ∈ C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2},
        1 / 16 < (‖(euc4ToEuc2Prod z).1‖ - 1) ^ 2 + (‖(euc4ToEuc2Prod z).2‖ - 1) ^ 2) ∧
      Set.range C.disc.framing ⊆ Metric.ball (0 : Euc4) 2 ∧
      (∀ z ∈ Set.range C.disc.framing,
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 17 / 16 ∧
        (euc4ToEuc2Prod z).1 0 < 0) := by
  let H : C(StandardHandle, Euc4) := ⟨basisBFramedMapA3 ∘ handleToEuc4,
    basisBFramedMapA3_smooth.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  have hInj : Injective H := basisB_handle_injective_A3
  haveI : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  haveI : CompactSpace StandardHandle := inferInstance
  let b : FramedDiskBoundary Euc4 ∅ :=
    ⟨H ∘ Subtype.val, (H.continuous.isClosedEmbedding hInj).isEmbedding.comp IsEmbedding.subtypeVal,
      disjoint_empty _⟩
  let D : CInfFramedDisc b := {
    framing := H
    agrees_boundary := fun _ => rfl
    disjoint_K := disjoint_empty _
    locally_injective := fun _ => ⟨univ, univ_mem, hInj.injOn⟩
    extMap := basisBFramedMapA3
    contMDiff_extMap := basisBFramedMapA3_smooth.contMDiff
    extMap_eq := fun _ => rfl }
  let C : SmoothCap4D b := {
    disc := D
    bij_fderiv := fun p => by
      simp only [D, chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_comp]
      have h0 : |euc4SndCLM (handleToEuc4 p) 0 / 8| < 1 / 4 := by
        simpa [euc4SndCLM, handleToEuc4] using (basisA_handle_angle p 0).trans_lt (by norm_num)
      have h1 : |euc4SndCLM (handleToEuc4 p) 1 / 8| < 1 / 4 := by
        simpa [euc4SndCLM, handleToEuc4] using (basisA_handle_angle p 1).trans_lt (by norm_num)
      exact basisB_regular_A3 _ h0 h1
    open_disj_bdy := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
      have hpq : q.1 = p := hInj hq
      exact (ne_of_lt (mem_ball_zero_iff.mp hp))
        (hpq ▸ mem_sphere_zero_iff_norm.mp q.2) }
  refine ⟨b, C, funext fun p => ?_, hInj, ?_, ?_, ?_, ?_⟩
  · have hu := mem_sphere_zero_iff_norm.mp p.2
    have hb : 0 < basisBBetaA3 ((p.1.2 : Euc2) 1 / 8) := by
      linarith [(basisB_angle_bounds_A3 ((basisA_handle_angle p.1 1).trans (by norm_num))).2.2.1]
    change basisBFramedMapA3 (handleToEuc4 p.1) = torusBasisBMap p
    unfold basisBFramedMapA3 torusBasisBMap torusThickMap
    simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos hb, hu,
      mul_one, basisBOffsetA3, sub_add_cancel, rotAngle2D_torusAntiE0, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    congr 2 <;> simp [basisBBetaA3, div_eq_mul_inv] <;> ring_nf
  · apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨p, q⟩ hpq
    exact hpq.1 (congrArg Prod.fst (hInj hpq.2))
  · rintro _ ⟨p, hp, rfl⟩
    exact basisB_open_radial_gt_A3 p hp
  · rintro _ ⟨p, rfl⟩
    obtain ⟨hx, hy, _⟩ := basisB_region_bounds_A3 p
    set z := basisBFramedMapA3 (handleToEuc4 p)
    have hnorm : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
      conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two, euc2ProdToEuc4,
        mkEuc4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
      ring
    apply mem_ball_zero_iff.mpr
    change ‖z‖ < 2
    nlinarith only [hnorm, norm_nonneg z, pow_le_pow_left₀ (norm_nonneg _) hx 2,
      pow_le_pow_left₀ (norm_nonneg _) hy 2]
  · rintro _ ⟨p, rfl⟩
    exact basisB_region_bounds_A3 p

end EuclideanBasisB_A3

section EuclideanGenusOneStage_A3

open EuclideanGeometry

lemma bijective_fderiv_of_local_leftInverse_A3
    {F G : Euc4 → Euc4} {z : Euc4}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G (F z))
    (hLeft : G ∘ F =ᶠ[𝓝 z] id) :
    Function.Bijective (fderiv ℝ F z) := by
  have h := hLeft.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hG hF, fderiv_id] at h
  have hInj : Function.Injective (fderiv ℝ F z) := fun v w hvw => by
    have hApp (u : Euc4) : fderiv ℝ G (F z) (fderiv ℝ F z u) = u :=
      congrArg (fun L : Euc4 →L[ℝ] Euc4 => L u) h
    rw [← hApp v, ← hApp w, hvw]
  exact ⟨hInj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hInj⟩

def chordDomA3 : Set Euc4 :=
  {z | ‖euc4FstCLM z‖ < 1 ∧ ‖euc4SndCLM z‖ < 3 / 2}

lemma isOpen_chordDomA3 : IsOpen chordDomA3 :=
  (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
    (isOpen_lt euc4SndCLM.continuous.norm continuous_const)

def chord4DInvA3 (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (WithLp.toLp 2 ![chordInv (torusThickInvTheta z),
    chordInv (torusThickInvPhi z)], torusThickInvV z)

lemma chordMap_bounds_A3 {q v : Euc2} (hq : ‖q‖ < 1) (hv : ‖v‖ < 3 / 2) :
    let w := torusChordMap (euc2ProdToEuc4 (q, v))
    w ∈ torusThickOpenDom ∧ torusThickInvTheta w = chordS1 (q 0) ∧
      torusThickInvPhi w = chordS1 (q 1) ∧ torusThickInvV w = v := by
  have hq0 : |q 0| < 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans_lt hq
  have hq1 : |q 1| < 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans_lt hq
  have hv0 := abs_lt.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv)
  have hv1 := abs_lt.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv)
  have hpos0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith
  have hpos1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith
  let w := torusChordMap (euc2ProdToEuc4 (q, v))
  have hR0 : ‖(euc4ToEuc2Prod w).1‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    simp only [w, torusChordMap, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4,
      norm_smul, Real.norm_eq_abs, abs_of_pos hpos0, norm_chordS1 (by linarith : |q 0| ≤ 2), mul_one]
  have hR1 : ‖(euc4ToEuc2Prod w).2‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    simp only [w, torusChordMap, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4,
      norm_smul, Real.norm_eq_abs, abs_of_pos hpos1, norm_chordS1 (by linarith : |q 1| ≤ 2), mul_one]
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · unfold torusThickInvTheta; rw [hR0]
    simp only [torusChordMap, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul,
      inv_mul_cancel₀ hpos0.ne', one_smul]
  · unfold torusThickInvPhi; rw [hR1]
    simp only [torusChordMap, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul,
      inv_mul_cancel₀ hpos1.ne', one_smul]
  · unfold torusThickInvV; rw [hR0, hR1]; ext i; fin_cases i <;> simp

lemma chordMap_leftInverse_A3 (z : Euc4) (hz : z ∈ chordDomA3) :
    chord4DInvA3 (torusChordMap z) = z := by
  let q := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  have hzEq : euc2ProdToEuc4 (q, v) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
  obtain ⟨_, hθ, hφ, hv⟩ := chordMap_bounds_A3 hz.1 hz.2
  change torusThickInvTheta (torusChordMap (euc2ProdToEuc4 (q, v))) = _ at hθ
  change torusThickInvPhi (torusChordMap (euc2ProdToEuc4 (q, v))) = _ at hφ
  change torusThickInvV (torusChordMap (euc2ProdToEuc4 (q, v))) = _ at hv
  rw [hzEq] at hθ hφ hv
  unfold chord4DInvA3
  have hq : ‖q‖ < 1 := hz.1
  rw [hθ, hφ, hv, chordInv_chordS1, chordInv_chordS1]
  · rw [← hzEq]; congr 1
  · exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans_lt (by linarith [hq])
  · exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans_lt (by linarith [hq])

lemma chordMap_smooth_A3 : ContDiffOn ℝ ∞ torusChordMap chordDomA3 := by
  have h0 (i : Fin 2) : ContDiffOn ℝ ∞ (fun z => chordS1 (euc4FstCLM z i)) chordDomA3 :=
    contDiffOn_chordS1.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp euc4FstCLM.contDiff).contDiffOn)
      (fun z hz => abs_lt.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4FstCLM z) i).trans_lt
        (lt_trans hz.1 (by norm_num : (1 : ℝ) < 2))))
  have h1 (i : Fin 2) : ContDiff ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) * euc4SndCLM z i) :=
    contDiff_const.add (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp euc4SndCLM.contDiff))
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    (((h1 0).contDiffOn.smul (h0 0)).prodMk ((h1 1).contDiffOn.smul (h0 1)))

lemma chordMap_bijective_fderiv_A3 (z : Euc4) (hz : z ∈ chordDomA3) :
    Function.Bijective (fderiv ℝ torusChordMap z) := by
  let q := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  obtain ⟨hw, hθ, hφ, _⟩ := chordMap_bounds_A3 hz.1 hz.2
  have hzEq : euc2ProdToEuc4 (q, v) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
  change torusChordMap (euc2ProdToEuc4 (q, v)) ∈ torusThickOpenDom at hw
  change torusThickInvTheta (torusChordMap (euc2ProdToEuc4 (q, v))) = _ at hθ
  change torusThickInvPhi (torusChordMap (euc2ProdToEuc4 (q, v))) = _ at hφ
  rw [hzEq] at hw hθ hφ
  have hchord (i : Fin 2) : -1 < chordS1 (q i) 0 := by
    have hi : |q i| < 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q i).trans_lt hz.1
    change -1 < 1 - (q i) ^ 2 / 2; nlinarith [(abs_lt.mp hi).1, (abs_lt.mp hi).2]
  have hInv := contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hw)
  have hCdTheta : ContDiffAt ℝ ∞ (chordInv ∘ torusThickInvTheta) (torusChordMap z) :=
    (contDiffOn_chordInv.contDiffAt
      ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mem_nhds
        (show -1 < torusThickInvTheta (torusChordMap z) 0 by rw [hθ]; exact hchord 0))).comp _ hInv.fst
  have hCdPhi : ContDiffAt ℝ ∞ (chordInv ∘ torusThickInvPhi) (torusChordMap z) :=
    (contDiffOn_chordInv.contDiffAt
      ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mem_nhds
        (show -1 < torusThickInvPhi (torusChordMap z) 0 by rw [hφ]; exact hchord 1))).comp _ hInv.snd.fst
  have hCoords : ContDiffAt ℝ ∞ (fun x => WithLp.toLp 2
      ![chordInv (torusThickInvTheta x), chordInv (torusThickInvPhi x)]) (torusChordMap z) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _
      (contDiffAt_pi.mpr fun i => by fin_cases i; exact hCdTheta; exact hCdPhi)
  have hCdInv : ContDiffAt ℝ ∞ chord4DInvA3 (torusChordMap z) :=
    euc2ProdToEuc4CLM.contDiff.contDiffAt.comp _ (hCoords.prodMk hInv.snd.snd)
  have hNear : ∀ᶠ w in 𝓝 z, w ∈ chordDomA3 := isOpen_chordDomA3.mem_nhds hz
  exact bijective_fderiv_of_local_leftInverse_A3
    ((chordMap_smooth_A3.contDiffAt (isOpen_chordDomA3.mem_nhds hz)).differentiableAt (by simp))
    (hCdInv.differentiableAt (by simp))
    (hNear.mono fun w hw => chordMap_leftInverse_A3 w hw)

def invertBaseA3 (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (inversion (0 : Euc2) (1 / 8) (euc4FstCLM z), euc4SndCLM z)

lemma invertBaseA3_involutive : Function.Involutive invertBaseA3 := fun z => by
  unfold invertBaseA3
  change euc2ProdToEuc4
    (inversion (0 : Euc2) (1 / 8) (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
      (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = z
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, inversion_inversion _ (by norm_num : (1 / 8 : ℝ) ≠ 0)]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma norm_invertBaseA3_first (z : Euc4) :
    ‖euc4FstCLM (invertBaseA3 z)‖ = (1 / 64 : ℝ) / ‖euc4FstCLM z‖ := by
  change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have h := dist_inversion_center (0 : Euc2) (euc4FstCLM z) (1 / 8 : ℝ)
  rw [dist_zero_right, dist_zero_right, show (1 / 8 : ℝ) ^ 2 = 1 / 64 by norm_num] at h
  exact h

lemma invertBaseA3_smooth {z : Euc4} (hz : euc4FstCLM z ≠ 0) :
    ContDiffAt ℝ ∞ invertBaseA3 z :=
  euc2ProdToEuc4CLM.contDiff.contDiffAt.comp _
    ((contDiffAt_const.inversion contDiffAt_const euc4FstCLM.contDiff.contDiffAt hz).prodMk
      euc4SndCLM.contDiff.contDiffAt)

def modelBaseDomA3 : Set Euc4 :=
  {z | (1 / 32 : ℝ) < ‖euc4FstCLM z‖ ∧ ‖euc4SndCLM z‖ < 3 / 2}

lemma isOpen_modelBaseDomA3 : IsOpen modelBaseDomA3 :=
  (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
    (isOpen_lt euc4SndCLM.continuous.norm continuous_const)

lemma invertBaseA3_maps {z : Euc4} (hz : z ∈ modelBaseDomA3) : invertBaseA3 z ∈ chordDomA3 := by
  refine ⟨?_, ?_⟩
  · rw [norm_invertBaseA3_first, div_lt_one (by linarith [hz.1])]; linarith [hz.1]
  · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ < _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hz.2

def genusOneBaseMapA3 : Euc4 → Euc4 := torusChordMap ∘ invertBaseA3

lemma genusOneBaseA3_smooth : ContDiffOn ℝ ∞ genusOneBaseMapA3 modelBaseDomA3 :=
  chordMap_smooth_A3.comp
    (fun _ hz => (invertBaseA3_smooth (norm_pos_iff.mp (by linarith [hz.1]))).contDiffWithinAt)
    (fun _ => invertBaseA3_maps)

lemma genusOneBaseA3_bijective_fderiv (z : Euc4) (hz : z ∈ modelBaseDomA3) :
    Function.Bijective (fderiv ℝ genusOneBaseMapA3 z) := by
  have hinv := (invertBaseA3_smooth (norm_pos_iff.mp (by linarith [hz.1]))).differentiableAt (by simp)
  have hinv' := (invertBaseA3_smooth (z := invertBaseA3 z) (norm_pos_iff.mp (by
    rw [norm_invertBaseA3_first]; exact div_pos (by norm_num) (by linarith [hz.1])))).differentiableAt (by simp)
  unfold genusOneBaseMapA3
  rw [fderiv_comp z
    ((chordMap_smooth_A3.contDiffAt (isOpen_chordDomA3.mem_nhds (invertBaseA3_maps hz))).differentiableAt
      (by simp)) hinv]
  exact (chordMap_bijective_fderiv_A3 _ (invertBaseA3_maps hz)).comp
    (bijective_fderiv_of_local_leftInverse_A3 hinv hinv' (Filter.Eventually.of_forall invertBaseA3_involutive))

lemma genusOneBaseA3_injOn : InjOn genusOneBaseMapA3 modelBaseDomA3 := by
  intro x hx y hy heq
  apply invertBaseA3_involutive.injective
  have hw := congrArg chord4DInvA3 heq
  exact (chordMap_leftInverse_A3 _ (invertBaseA3_maps hx)).symm.trans
    (hw.trans (chordMap_leftInverse_A3 _ (invertBaseA3_maps hy)))

def chordCircleA3 (a : BoundaryS1) (i : Fin 2) : BoundaryS1 :=
  ⟨chordS1 ((1 / 4 : ℝ) * (a : Euc2) i),
    mem_sphere_zero_iff_norm.mpr (norm_chordS1 (by
      have hi : |(a : Euc2) i| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le a.1 i).trans_eq (mem_sphere_zero_iff_norm.mp a.2)
      rw [abs_mul]; norm_num; linarith))⟩

def genusOneSeamA3 (a : BoundaryS1) : torusPuncturedBdry :=
  ⟨(chordCircleA3 a 0, chordCircleA3 a 1), by
    have hi (i : Fin 2) : |(1 / 4 : ℝ) * a.1 i| ≤ 2 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le a.1 i).trans_eq (mem_sphere_zero_iff_norm.mp a.2)
      rw [abs_mul]; norm_num; linarith
    change ‖chordS1 ((1 / 4 : ℝ) * a.1 0) - torusBaseE0‖ ^ 2 +
      ‖chordS1 ((1 / 4 : ℝ) * a.1 1) - torusBaseE0‖ ^ 2 = _
    rw [norm_sq_chordS1_sub_e0 (hi 0), norm_sq_chordS1_sub_e0 (hi 1)]
    have h := euc2_norm_sq_expand a.1
    rw [mem_sphere_zero_iff_norm.mp a.2] at h; nlinarith only [h]⟩

private lemma chordInv_sq_A3 {a : Euc2} (ha : ‖a‖ = 1) (h : -1 < a 0) :
    chordInv a ^ 2 = ‖a - torusBaseE0‖ ^ 2 := by
  have hunit := euc2_norm_sq_expand a
  rw [ha] at hunit
  have hPos : 0 < (1 + a 0) / 2 := by linarith
  have h0 : a 1 ^ 2 = (1 - a 0) * (1 + a 0) := by nlinarith
  rw [chordInv, div_pow, Real.sq_sqrt hPos.le, h0, euc2_norm_sq_expand]
  simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
  have hDiv : (1 - a 0) * (1 + a 0) / ((1 + a 0) / 2) = 2 * (1 - a 0) := by
    field_simp [show 1 + a 0 ≠ 0 by linarith]
  rw [hDiv]; nlinarith

private lemma genusOneSeamA3_bijective : Function.Bijective genusOneSeamA3 := by
  constructor
  · intro a b heq
    have hBound (x : BoundaryS1) (i : Fin 2) : |(1 / 4 : ℝ) * x.1 i| < 2 := by
      have hi := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x.1 i).trans_eq
        (mem_sphere_zero_iff_norm.mp x.2)
      rw [abs_mul]; norm_num; linarith
    have hθ := congrArg (fun x : torusPuncturedBdry => chordInv x.1.1.1) heq
    have hφ := congrArg (fun x : torusPuncturedBdry => chordInv x.1.2.1) heq
    change chordInv (chordS1 ((1 / 4 : ℝ) * a.1 0)) = chordInv (chordS1 ((1 / 4 : ℝ) * b.1 0)) at hθ
    change chordInv (chordS1 ((1 / 4 : ℝ) * a.1 1)) = chordInv (chordS1 ((1 / 4 : ℝ) * b.1 1)) at hφ
    rw [chordInv_chordS1 (hBound a 0), chordInv_chordS1 (hBound b 0)] at hθ
    rw [chordInv_chordS1 (hBound a 1), chordInv_chordS1 (hBound b 1)] at hφ
    apply Subtype.ext; ext i; fin_cases i
    · change a.1 0 = b.1 0; linarith
    · change a.1 1 = b.1 1; linarith
  · intro a
    have h (u : BoundaryS1) (hu : ‖u.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16) : -1 < u.1 0 := by
      have hcoord : |(u.1 - torusBaseE0) 0| ≤ ‖u.1 - torusBaseE0‖ :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ _)
      have hnorm : ‖u.1 - torusBaseE0‖ ≤ 1 / 4 := by nlinarith [norm_nonneg (u.1 - torusBaseE0)]
      have hl := (abs_le.mp (hcoord.trans hnorm)).1
      change -(1 / 4 : ℝ) ≤ u.1 0 - 1 at hl; linarith
    have ha := a.2
    change ‖a.1.1.1 - torusBaseE0‖ ^ 2 + ‖a.1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 at ha
    have hθ := h a.1.1 (by nlinarith)
    have hφ := h a.1.2 (by nlinarith)
    let u : Euc2 := WithLp.toLp 2 ![4 * chordInv a.1.1.1, 4 * chordInv a.1.2.1]
    have hu : ‖u‖ = 1 := by
      have hsq := euc2_norm_sq_expand u
      change ‖u‖ ^ 2 = (4 * chordInv a.1.1.1) ^ 2 + (4 * chordInv a.1.2.1) ^ 2 at hsq
      have haθ := chordInv_sq_A3 (mem_sphere_zero_iff_norm.mp a.1.1.2) hθ
      have haφ := chordInv_sq_A3 (mem_sphere_zero_iff_norm.mp a.1.2.2) hφ
      nlinarith only [norm_nonneg u, hsq, haθ, haφ, ha]
    refine ⟨⟨u, mem_sphere_zero_iff_norm.mpr hu⟩, Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
    · change chordS1 ((1 / 4 : ℝ) * (4 * chordInv a.1.1.1)) = _
      rw [show (1 / 4 : ℝ) * (4 * chordInv a.1.1.1) = chordInv a.1.1.1 by ring]
      exact chordS1_chordInv (mem_sphere_zero_iff_norm.mp a.1.1.2) hθ
    · change chordS1 ((1 / 4 : ℝ) * (4 * chordInv a.1.2.1)) = _
      rw [show (1 / 4 : ℝ) * (4 * chordInv a.1.2.1) = chordInv a.1.2.1 by ring]
      exact chordS1_chordInv (mem_sphere_zero_iff_norm.mp a.1.2.2) hφ

def genusOneSeamHomeomorphA3 : BoundaryS1 ≃ₜ torusPuncturedBdry := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hcont (i : Fin 2) : Continuous (chordCircleA3 · i) := by
    apply Continuous.subtype_mk
    have hp : Continuous (fun x : BoundaryS1 => (1 / 4 : ℝ) * x.1 i) :=
      continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val)
    refine contDiffOn_chordS1.continuousOn.comp_continuous hp fun x => ?_
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x.1 i).trans_eq (mem_sphere_zero_iff_norm.mp x.2)
    constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
  exact (isHomeomorph_iff_continuous_bijective.mpr
    ⟨((hcont 0).prodMk (hcont 1)).subtype_mk _, genusOneSeamA3_bijective⟩).homeomorph

def chordPairA3 (q : Euc2) (hq : ‖q‖ < 1) : BoundaryS1 × BoundaryS1 :=
  (⟨chordS1 (q 0), mem_sphere_zero_iff_norm.mpr (norm_chordS1 (by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans_lt hq; linarith))⟩,
   ⟨chordS1 (q 1), mem_sphere_zero_iff_norm.mpr (norm_chordS1 (by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans_lt hq; linarith))⟩)

private lemma chordPairA3_distance (q : Euc2) (hq : ‖q‖ < 1) :
    ‖(chordPairA3 q hq).1.1 - torusBaseE0‖ ^ 2 + ‖(chordPairA3 q hq).2.1 - torusBaseE0‖ ^ 2 = ‖q‖ ^ 2 := by
  have h (i : Fin 2) : |q i| ≤ 2 := by
    have hi := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q i).trans_lt hq; linarith
  change ‖chordS1 (q 0) - torusBaseE0‖ ^ 2 + ‖chordS1 (q 1) - torusBaseE0‖ ^ 2 = _
  rw [norm_sq_chordS1_sub_e0 (h 0), norm_sq_chordS1_sub_e0 (h 1), euc2_norm_sq_expand]

lemma chordMap_model_iff_A3 {q : Euc2} (hq : ‖q‖ < 1) (v : ClosedD2) :
    torusChordMap (euc2ProdToEuc4 (q, v.1)) ∈ modelPuncturedTorus4D ↔ 1 / 4 ≤ ‖q‖ := by
  let c := chordPairA3 q hq
  have hval : torusChordMap (euc2ProdToEuc4 (q, v.1)) = torusThickMap c.1.1 c.2.1 v.1 := by
    simp [torusChordMap, c, chordPairA3]
  rw [hval]
  constructor
  · rintro ⟨p, hp, heq⟩
    have he : p = (c, v) := torusThickMap_injOn heq
    subst p
    have h : 1 / 16 ≤ ‖c.1.1 - torusBaseE0‖ ^ 2 + ‖c.2.1 - torusBaseE0‖ ^ 2 := hp.1
    rw [chordPairA3_distance] at h; nlinarith [norm_nonneg q]
  · intro h
    refine ⟨(c, v), ⟨?_, mem_univ v⟩, rfl⟩
    change 1 / 16 ≤ ‖c.1.1 - torusBaseE0‖ ^ 2 + ‖c.2.1 - torusBaseE0‖ ^ 2
    rw [chordPairA3_distance]; nlinarith

lemma chordMap_mem_modelInt_A3 {q : Euc2} (hq : ‖q‖ < 1) (hq' : 1 / 4 < ‖q‖)
    (v : ClosedD2) (hv : (v : Euc2) ∈ OpenD2) :
    torusChordMap (euc2ProdToEuc4 (q, v.1)) ∈ modelPuncturedTorus4DInt := by
  refine ⟨(chordPairA3 q hq, v), ⟨?_, hv⟩, by simp [torusChordMap, chordPairA3]⟩
  change 1 / 16 < ‖(chordPairA3 q hq).1.1 - torusBaseE0‖ ^ 2 +
    ‖(chordPairA3 q hq).2.1 - torusBaseE0‖ ^ 2
  rw [chordPairA3_distance]; nlinarith

/-- Explicit boundary of the genus-1 Euclidean model stage: `p ↦ torusChordMap ((1/64) • u, v)`. -/
def genusOneBaseBoundaryA3 : FramedDiskBoundary Euc4 ∅ := by
  have hdom (p : attachingRegion) : handleToEuc4 p.1 ∈ modelBaseDomA3 :=
    ⟨by simpa [handleToEuc4, euc4FstCLM, mem_sphere_zero_iff_norm.mp p.2] using
      (show (1 / 32 : ℝ) < 1 by norm_num),
     by
      change ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).2‖ < 3 / 2
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      linarith [mem_closedBall_zero_iff.mp p.1.2.2]⟩
  refine ⟨fun p => genusOneBaseMapA3 (handleToEuc4 p.1), ?_, disjoint_empty _⟩
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact :
      IsCompact {p : StandardHandle | (p.1 : Euc2) ∈ Metric.sphere 0 1})
  have hcont : Continuous (fun p : attachingRegion => genusOneBaseMapA3 (handleToEuc4 p.1)) :=
    genusOneBaseA3_smooth.continuousOn.comp_continuous
      (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val) hdom
  exact (hcont.isClosedEmbedding (fun p q heq =>
    Subtype.ext (isEmbedding_handleToEuc4.injective (genusOneBaseA3_injOn (hdom p) (hdom q) heq)))).isEmbedding

lemma genusOneBaseBoundaryA3_map (p : attachingRegion) :
    genusOneBaseBoundaryA3.map p =
      torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (p.1.1 : Euc2), (p.1.2 : Euc2))) := by
  have hnorm := mem_sphere_zero_iff_norm.mp p.2
  have hInv : inversion (0 : Euc2) (1 / 8) (p.1.1 : Euc2) = (1 / 64 : ℝ) • (p.1.1 : Euc2) := by
    rw [inversion, dist_zero_right, hnorm]
    simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
    congr 1; norm_num
  change torusChordMap (euc2ProdToEuc4
    (inversion (0 : Euc2) (1 / 8) (euc4FstCLM (handleToEuc4 p.1)),
      euc4SndCLM (handleToEuc4 p.1))) = _
  simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, hInv]

lemma genusOneBaseA3_norm (p : StandardHandle) :
    ‖euc4FstCLM (invertBaseA3 (handleToEuc4 p))‖ = (1 / 64 : ℝ) / ‖(p.1 : Euc2)‖ := by
  rw [norm_invertBaseA3_first]; simp [euc4FstCLM, handleToEuc4]

lemma genusOneBaseDomA3_of_ge (p : StandardHandle) (hp : 1 / 16 ≤ ‖(p.1 : Euc2)‖) :
    handleToEuc4 p ∈ modelBaseDomA3 := by
  constructor
  · change (1 / 32 : ℝ) < ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
  · change ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ < 3 / 2
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    linarith [mem_closedBall_zero_iff.mp p.2.2]

lemma genusOneBaseA3_in_torus_iff (p : StandardHandle) (hp : 1 / 16 ≤ ‖(p.1 : Euc2)‖) :
    genusOneBaseMapA3 (handleToEuc4 p) ∈ modelPuncturedTorus4D ↔ ‖(p.1 : Euc2)‖ = 1 / 16 := by
  let q := euc4FstCLM (invertBaseA3 (handleToEuc4 p))
  have hq : ‖q‖ < 1 := (invertBaseA3_maps (genusOneBaseDomA3_of_ge p hp)).1
  have hval : genusOneBaseMapA3 (handleToEuc4 p) = torusChordMap (euc2ProdToEuc4 (q, p.2.1)) := by
    simp [genusOneBaseMapA3, q, invertBaseA3, euc4FstCLM, euc4SndCLM, handleToEuc4]
  rw [hval, chordMap_model_iff_A3 hq p.2]
  change 1 / 4 ≤ ‖euc4FstCLM (invertBaseA3 (handleToEuc4 p))‖ ↔ _
  rw [genusOneBaseA3_norm, le_div_iff₀ (by linarith)]
  constructor <;> intro heq <;> linarith

lemma genusOne_seam_open_A3 (p : StandardHandle)
    (hp : ‖(p.1 : Euc2)‖ = 1 / 16) (hv : (p.2 : Euc2) ∈ OpenD2) :
    ∃ W : Set Euc4, IsOpen W ∧ genusOneBaseMapA3 (handleToEuc4 p) ∈ W ∧
      W ⊆ genusOneBaseMapA3 '' (handleToEuc4 '' (handleInterior ∩ {q | 1 / 16 < ‖(q.1 : Euc2)‖})) ∪
        modelPuncturedTorus4DInt ∪
        genusOneBaseMapA3 '' (handleToEuc4 '' ({q | ‖(q.1 : Euc2)‖ = 1 / 16} ∩ {q | (q.2 : Euc2) ∈ OpenD2})) := by
  let V : Set Euc4 := {x | (1 / 64 : ℝ) < ‖euc4FstCLM x‖ ∧ ‖euc4FstCLM x‖ < 1 / 2 ∧ ‖euc4SndCLM x‖ < 1}
  have hV : IsOpen V := (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
    ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  refine ⟨torusChordMap '' V, ?_, ?_, ?_⟩
  · exact isOpen_image_of_contMDiffOn_bijective_fderiv isOpen_chordDomA3
      chordMap_smooth_A3.contMDiffOn
      (fun z hz => by simpa [chartAt_self_eq] using chordMap_bijective_fderiv_A3 z hz)
      hV (fun z hz => ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩)
  · refine ⟨invertBaseA3 (handleToEuc4 p), ?_, rfl⟩
    have h : ‖euc4FstCLM (invertBaseA3 (handleToEuc4 p))‖ = 1 / 4 := by
      rw [genusOneBaseA3_norm, hp]; norm_num
    refine ⟨by linarith, by linarith, ?_⟩
    simpa [invertBaseA3, euc4SndCLM, handleToEuc4] using (mem_ball_zero_iff.mp hv)
  · rintro _ ⟨x, hx, rfl⟩
    have hq := hx.2.1; have hvx := hx.2.2
    let v : ClosedD2 := ⟨euc4SndCLM x, mem_closedBall_zero_iff.mpr hvx.le⟩
    by_cases hout : 1 / 4 < ‖euc4FstCLM x‖
    · refine Or.inl (Or.inr ?_)
      have h := chordMap_mem_modelInt_A3 (by linarith : ‖euc4FstCLM x‖ < 1) hout v
        (mem_ball_zero_iff.mpr hvx)
      rw [show euc2ProdToEuc4 (euc4FstCLM x, v.1) = x from euc2ProdToEuc4_euc4ToEuc2Prod x] at h
      exact h
    have hnorm : ‖euc4FstCLM (invertBaseA3 x)‖ < 1 := by
      rw [norm_invertBaseA3_first, div_lt_one (by linarith [hx.1])]; exact hx.1
    have hge : 1 / 16 ≤ ‖euc4FstCLM (invertBaseA3 x)‖ := by
      rw [norm_invertBaseA3_first, le_div_iff₀ (by linarith [hx.1])]; linarith
    let q : StandardHandle := (⟨euc4FstCLM (invertBaseA3 x), mem_closedBall_zero_iff.mpr hnorm.le⟩, v)
    have hqeq : handleToEuc4 q = invertBaseA3 x := by simp [q, v, invertBaseA3, euc4FstCLM, euc4SndCLM, handleToEuc4]
    have heq : genusOneBaseMapA3 (handleToEuc4 q) = torusChordMap x := by
      rw [hqeq, genusOneBaseMapA3, Function.comp_apply, invertBaseA3_involutive]
    rcases lt_or_eq_of_le hge with hlt | he
    · exact Or.inl (Or.inl ⟨_, ⟨q, ⟨⟨mem_ball_zero_iff.mpr hnorm, mem_ball_zero_iff.mpr hvx⟩, hlt⟩, rfl⟩, heq⟩)
    · exact Or.inr ⟨_, ⟨q, ⟨he.symm, mem_ball_zero_iff.mpr hvx⟩, rfl⟩, heq⟩

lemma torusThickMap_mem_ball_two_A3 {θ φ v : Euc2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ ≤ 1) :
    torusThickMap θ φ v ∈ Metric.ball (0 : Euc4) 2 := by
  have h0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv)
  have h1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv)
  let z := torusThickMap θ φ v
  have hs : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
    rw [euc2_norm_sq_expand, euc2_norm_sq_expand, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [euc4ToEuc2Prod, mkEuc2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; ring
  have hpos0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith
  have hpos1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith
  change ‖torusThickMap θ φ v‖ ^ 2 =
    ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ ^ 2 + ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ ^ 2 at hs
  unfold torusThickMap at hs
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_smul, hθ, hφ,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos0, abs_of_pos hpos1, mul_one, mul_one] at hs
  change ‖z‖ ^ 2 = _ at hs
  apply mem_ball_zero_iff.mpr
  have hsq0 := pow_le_pow_left₀ hpos0.le (show 1 + (1 / 4 : ℝ) * v 0 ≤ 5 / 4 by linarith [h0.2]) 2
  have hsq1 := pow_le_pow_left₀ hpos1.le (show 1 + (1 / 4 : ℝ) * v 1 ≤ 5 / 4 by linarith [h1.2]) 2
  nlinarith [norm_nonneg z]

set_option maxHeartbeats 800000 in
/-- **Genus-1 Euclidean Model Stage with Full Radial, Boundary, and Inner-Hole Bounds**:
Constructs `S : SmoothModelSurfaceStage4D genusOneBaseBoundaryA3` inside `Metric.ball 0 2`
with `genus = 1`, `torusMap 0 = id`, every point of `S.toThickened.thickening` in the
torus-thickening shell `(‖z.1‖ - 1)^2 + (‖z.2‖ - 1)^2 ≤ 1/16`, and completely disjoint
from the inner chord disc `torusChordMap '' {‖q‖ < 1/64 ∧ ‖v‖ ≤ 1}`! -/
theorem exists_genusOne_modelStage_radial_bound_ball_two_A3 :
    ∃ (S : SmoothModelSurfaceStage4D genusOneBaseBoundaryA3),
      ∃ hGenus : S.toThickened.genus = 1,
        S.torusMap ((0 : Fin 1).cast hGenus.symm) = id ∧
        S.toThickened.thickening ⊆ Metric.ball (0 : Euc4) 2 ∧
        (∀ z ∈ S.toThickened.thickening,
          (‖(euc4ToEuc2Prod z).1‖ - 1) ^ 2 + (‖(euc4ToEuc2Prod z).2‖ - 1) ^ 2 ≤ 1 / 16) ∧
        Disjoint S.toThickened.thickening
          (torusChordMap '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 / 64 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ∧
        (∀ z ∈ S.toThickened.thickening,
          |(euc4ToEuc2Prod z).1 1| ≤ 1 / 256 → |(euc4ToEuc2Prod z).2 1| ≤ 1 / 256 →
          ((euc4ToEuc2Prod z).1 0 - 1) + ((euc4ToEuc2Prod z).2 0 - 1) < -(1 / 2 : ℝ)) := by
  let u : Fin 1 → Euc2 := fun _ => 0
  let δ : Fin 1 → ℝ := fun _ => 1 / 16
  have hP (p : StandardHandle) :
      (∀ j : Fin 1, δ j ≤ ‖(p.1 : Euc2) - u j‖) ↔ 1 / 16 ≤ ‖(p.1 : Euc2)‖ := by simp [u, δ]
  have hStrict (p : StandardHandle) :
      (∀ j : Fin 1, δ j < ‖(p.1 : Euc2) - u j‖) ↔ 1 / 16 < ‖(p.1 : Euc2)‖ := by simp [u, δ]
  have hdom : handleToEuc4 '' {p : StandardHandle | ∀ j, δ j ≤ ‖(p.1 : Euc2) - u j‖} ⊆ modelBaseDomA3 := by
    rintro _ ⟨p, hp, rfl⟩; exact genusOneBaseDomA3_of_ge p ((hP p).mp hp)
  have hInter :
      (genusOneBaseMapA3 '' (handleToEuc4 '' {p : StandardHandle | ∀ j, δ j ≤ ‖(p.1 : Euc2) - u j‖})) ∩
        (id '' modelPuncturedTorus4D) =
      genusOneBaseMapA3 '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1 / 16}) := by
    rw [Set.image_id]; ext y; constructor
    · rintro ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, ht⟩
      exact ⟨_, ⟨p, (genusOneBaseA3_in_torus_iff p ((hP p).mp hp)).mp ht, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      change ‖(p.1 : Euc2)‖ = 1 / 16 at hp
      exact ⟨⟨_, ⟨p, (hP p).mpr hp.ge, rfl⟩, rfl⟩, (genusOneBaseA3_in_torus_iff p hp.ge).mpr hp⟩
  let S := SmoothModelSurfaceStage4D.ofMultiPuncturedBase (g := 1) (b := genusOneBaseBoundaryA3)
    (by omega) u δ (fun _ => by norm_num [δ]) (fun _ => by norm_num [u, δ])
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
    genusOneBaseMapA3 modelBaseDomA3 isOpen_modelBaseDomA3 genusOneBaseA3_smooth.contMDiffOn
    (fun z hz => by simpa [chartAt_self_eq] using genusOneBaseA3_bijective_fderiv z hz)
    hdom (genusOneBaseA3_injOn.mono hdom) (disjoint_empty _) (fun _ => rfl)
    (fun _ => id) (fun _ => Set.univ) (fun _ => isOpen_univ)
    (fun _ => contMDiff_id.contMDiffOn)
    (fun _ z _ => by simpa [chartAt_self_eq, fderiv_id] using Function.bijective_id)
    (fun _ => Set.subset_univ _) (fun _ _ _ _ _ h => h)
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim) (fun _ => disjoint_empty _)
    (fun _ => genusOneSeamHomeomorphA3)
    (fun _ p => by
      have hnorm := mem_sphere_zero_iff_norm.mp p.2
      have hInv : inversion (0 : Euc2) (1 / 8) ((1 / 16 : ℝ) • (p.1.1 : Euc2)) =
          (1 / 4 : ℝ) • (p.1.1 : Euc2) := by
        rw [inversion, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), hnorm]
        simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, smul_smul]; norm_num
      have hS (a : BoundaryS1) : genusOneSeamHomeomorphA3 a = genusOneSeamA3 a := rfl
      rw [hS]
      change genusOneBaseMapA3 (euc2ProdToEuc4 (0 + (1 / 16 : ℝ) • p.1.1.1, p.1.2.1)) =
        torusThickMap (chordS1 ((1 / 4 : ℝ) * p.1.1.1 0)) (chordS1 ((1 / 4 : ℝ) * p.1.1.1 1)) p.1.2.1
      rw [zero_add]
      let z := euc2ProdToEuc4 ((1 / 16 : ℝ) • p.1.1.1, p.1.2.1)
      change torusChordMap (euc2ProdToEuc4
        (inversion (0 : Euc2) (1 / 8) (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) = _
      dsimp only [z]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hInv]
      simp only [torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul])
    (fun _ => by simpa only [u, δ, sub_zero] using hInter)
    (fun _ p hp hv => by
      have hSet : {p : StandardHandle | ∀ j, δ j < ‖(p.1 : Euc2) - u j‖} =
          {p : StandardHandle | 1 / 16 < ‖(p.1 : Euc2)‖} := Set.ext hStrict
      rw [hSet]
      simpa only [u, δ, sub_zero, Set.image_id] using
        genusOne_seam_open_A3 p (by simpa only [u, δ, sub_zero] using hp) hv)
  obtain ⟨hGenus, hThick, _, _⟩ := S.property
  have hTorRep : ∀ z ∈ S.val.toThickened.thickening,
      ∃ (θ φ : BoundaryS1) (v : ClosedD2), z = torusThickMap θ.1 φ.1 v.1 := by
    intro z hz
    rw [hThick] at hz
    rcases hz with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hU
    · have hq := (invertBaseA3_maps (genusOneBaseDomA3_of_ge p ((hP p).mp hp))).1
      let c := chordPairA3 (euc4FstCLM (invertBaseA3 (handleToEuc4 p))) hq
      exact ⟨c.1, c.2, p.2, by
        simp [genusOneBaseMapA3, c, chordPairA3, torusChordMap, invertBaseA3, euc4FstCLM, euc4SndCLM, handleToEuc4]⟩
    · rcases mem_iUnion.mp hU with ⟨j, hj⟩
      rw [Set.image_id] at hj
      rcases hj with ⟨⟨⟨θ, φ⟩, v⟩, _, rfl⟩
      exact ⟨θ, φ, v, rfl⟩
  have hDisjHole : Disjoint S.val.toThickened.thickening
      (torusChordMap '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 / 64 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    rw [Set.disjoint_left]
    intro y hyS hyH
    rcases hyH with ⟨z, ⟨hz1, hz2⟩, rfl⟩
    have hzDom : z ∈ chordDomA3 :=
      ⟨show ‖euc4FstCLM z‖ < 1 by change ‖(euc4ToEuc2Prod z).1‖ < 1; linarith,
       show ‖euc4SndCLM z‖ < 3 / 2 by change ‖(euc4ToEuc2Prod z).2‖ < 3 / 2; linarith⟩
    rw [hThick] at hyS
    rcases hyS with ⟨_, ⟨p, hp, rfl⟩, heq⟩ | hU
    · have hinvDom : invertBaseA3 (handleToEuc4 p) ∈ chordDomA3 :=
        invertBaseA3_maps (genusOneBaseDomA3_of_ge p ((hP p).mp hp))
      have hEqInv : invertBaseA3 (handleToEuc4 p) = z := by
        have h1 := congrArg chord4DInvA3 heq
        exact (chordMap_leftInverse_A3 _ hinvDom).symm.trans (h1.trans (chordMap_leftInverse_A3 _ hzDom))
      have hnorm : ‖euc4FstCLM (invertBaseA3 (handleToEuc4 p))‖ = ‖(euc4ToEuc2Prod z).1‖ := by
        rw [hEqInv]; rfl
      rw [genusOneBaseA3_norm] at hnorm
      have hp1 : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
      have hp0 : 0 < ‖(p.1 : Euc2)‖ := by linarith [(hP p).mp hp]
      have hge : (1 / 64 : ℝ) ≤ (1 / 64 : ℝ) / ‖(p.1 : Euc2)‖ := by
        rw [le_div_iff₀ hp0]; linarith
      linarith
    · rcases mem_iUnion.mp hU with ⟨j, hj⟩
      rw [Set.image_id] at hj
      let v : ClosedD2 := ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz2⟩
      have hzeq : torusChordMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, v.1)) = torusChordMap z := by
        simp [v, euc2ProdToEuc4_euc4ToEuc2Prod]
      rw [← hzeq, chordMap_model_iff_A3 (by linarith : ‖(euc4ToEuc2Prod z).1‖ < 1) v] at hj
      linarith
  refine ⟨S.val, hGenus, rfl, ?_, ?_, hDisjHole, ?_⟩
  · intro z hz
    obtain ⟨θ, φ, v, rfl⟩ := hTorRep z hz
    exact torusThickMap_mem_ball_two_A3 (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
  · intro z hz
    obtain ⟨θ, φ, v, rfl⟩ := hTorRep z hz
    exact torusThickMap_radial_sq_bound_A3 (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
  · intro z hz hz1 hz2
    obtain ⟨θ, φ, v, rfl⟩ := hTorRep z hz
    have hv := mem_closedBall_zero_iff.mp v.2
    have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans hv)
    have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans hv)
    have ha0 : 3 / 4 ≤ 1 + (1 / 4 : ℝ) * v.1 0 := by linarith [hv0.1]
    have ha1 : 3 / 4 ≤ 1 + (1 / 4 : ℝ) * v.1 1 := by linarith [hv1.1]
    have hθ1 : |θ.1 1| ≤ 1 / 192 := by
      simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul] at hz1
      rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + (1 / 4 : ℝ) * v.1 0)] at hz1
      nlinarith
    have hφ1 : |φ.1 1| ≤ 1 / 192 := by
      simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul] at hz2
      rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + (1 / 4 : ℝ) * v.1 1)] at hz2
      nlinarith
    have hθsq : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
      have := euc2_norm_sq_expand θ.1; rw [mem_sphere_zero_iff_norm.mp θ.2] at this; linarith
    have hφsq : φ.1 0 ^ 2 + φ.1 1 ^ 2 = 1 := by
      have := euc2_norm_sq_expand φ.1; rw [mem_sphere_zero_iff_norm.mp φ.2] at this; linarith
    have hθabs : (99 / 100 : ℝ) < |θ.1 0| := by
      have h1 : θ.1 1 ^ 2 ≤ (1 / 192 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (θ.1 1)]
      rw [← sq_abs (θ.1 0)] at hθsq
      nlinarith [abs_nonneg (θ.1 0)]
    have hφabs : (99 / 100 : ℝ) < |φ.1 0| := by
      have h1 : φ.1 1 ^ 2 ≤ (1 / 192 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (φ.1 1)]
      rw [← sq_abs (φ.1 0)] at hφsq
      nlinarith [abs_nonneg (φ.1 0)]
    have hnotBoth : ¬ (0 < θ.1 0 ∧ 0 < φ.1 0) := by
      rintro ⟨hθp, hφp⟩
      have hθ0 : (99 / 100 : ℝ) < θ.1 0 := by rwa [abs_of_pos hθp] at hθabs
      have hφ0 : (99 / 100 : ℝ) < φ.1 0 := by rwa [abs_of_pos hφp] at hφabs
      have hrtθ : (9 / 10 : ℝ) ≤ Real.sqrt ((1 + θ.1 0) / 2) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      have hrtφ : (9 / 10 : ℝ) ≤ Real.sqrt ((1 + φ.1 0) / 2) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      have hcθ : |chordInv θ.1| ≤ 1 / 128 := by
        unfold chordInv
        rw [abs_div, abs_of_pos (show 0 < Real.sqrt ((1 + θ.1 0) / 2) by linarith only [hrtθ]),
          div_le_iff₀ (show 0 < Real.sqrt ((1 + θ.1 0) / 2) by linarith only [hrtθ])]
        linarith only [hθ1, hrtθ]
      have hcφ : |chordInv φ.1| ≤ 1 / 128 := by
        unfold chordInv
        rw [abs_div, abs_of_pos (show 0 < Real.sqrt ((1 + φ.1 0) / 2) by linarith only [hrtφ]),
          div_le_iff₀ (show 0 < Real.sqrt ((1 + φ.1 0) / 2) by linarith only [hrtφ])]
        linarith only [hφ1, hrtφ]
      let q : Euc2 := WithLp.toLp 2 ![chordInv θ.1, chordInv φ.1]
      have hqnorm : ‖q‖ < 1 / 64 := by
        have hsq := euc2_norm_sq_expand q
        change ‖q‖ ^ 2 = chordInv θ.1 ^ 2 + chordInv φ.1 ^ 2 at hsq
        have h1 : chordInv θ.1 ^ 2 ≤ (1 / 128 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (chordInv θ.1)]
        have h2 : chordInv φ.1 ^ 2 ≤ (1 / 128 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (chordInv φ.1)]
        nlinarith [norm_nonneg q]
      have hmemH : torusThickMap θ.1 φ.1 v.1 ∈
          torusChordMap '' {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1 / 64 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} := by
        refine ⟨euc2ProdToEuc4 (q, v.1), ⟨by simpa using hqnorm, by simpa using hv⟩, ?_⟩
        unfold torusChordMap
        simp only [euc4ToEuc2Prod_euc2ProdToEuc4, q, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [chordS1_chordInv (mem_sphere_zero_iff_norm.mp θ.2) (by linarith),
          chordS1_chordInv (mem_sphere_zero_iff_norm.mp φ.2) (by linarith)]
      exact Set.disjoint_left.mp hDisjHole hz hmemH
    have hθle1 : θ.1 0 ≤ 1 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le θ.1 0).trans_eq (mem_sphere_zero_iff_norm.mp θ.2)
      exact (abs_le.mp this).2
    have hφle1 : φ.1 0 ≤ 1 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le φ.1 0).trans_eq (mem_sphere_zero_iff_norm.mp φ.2)
      exact (abs_le.mp this).2
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul]
    by_cases hθp : 0 < θ.1 0
    · have hφn : φ.1 0 ≤ 0 := not_lt.mp fun hφp => hnotBoth ⟨hθp, hφp⟩
      have hφneg : φ.1 0 < -(99 / 100 : ℝ) := by rw [abs_of_nonpos hφn] at hφabs; linarith
      nlinarith
    · have hθneg : θ.1 0 < -(99 / 100 : ℝ) := by rw [abs_of_nonpos (not_lt.mp hθp)] at hθabs; linarith
      nlinarith

end EuclideanGenusOneStage_A3

section EuclideanHeightOneModel

/-- **Explicit Embedded Genus-1 Height-1 Model Grope in `Metric.ball 0 2`**:
Combines `exists_genusOne_modelStage_radial_bound_ball_two_A3`,
`exists_euclidean_framed_basisA_cap_ball_two_A3`, and
`exists_euclidean_framed_basisB_cap_radial_ball_two_A3` into a literal `SmoothModelGrope4D genusOneBaseBoundaryA3 1`
inside `Metric.ball (0 : Euc4) 2` with:
- embedded, pairwise disjoint, zero-double-point caps `C_A` and `C_B`,
- explicit boundary `genusOneBaseBoundaryA3` (`p ↦ torusChordMap ((1/64) • u, v)`),
- complete avoidance of the inner chord hole `torusChordMap '' {‖q‖ < 1/64 ∧ ‖v‖ ≤ 1}`,
- the half-space bound `|(z.1) 1|, |(z.2) 1| ≤ 1/256 → (z.1 0 - 1) + (z.2 0 - 1) < -1/2`! -/
theorem exists_euclidean_height1_modelGrope_ball_two_A3 :
    ∃ (G : SmoothModelGrope4D genusOneBaseBoundaryA3 1),
      G.stage.toThickened.genus = 1 ∧
      G.carrier ⊆ Metric.ball (0 : Euc4) 2 ∧
      (∀ j, Injective (G.childA j).disc.framing) ∧
      (∀ j, Injective (G.childB j).disc.framing) ∧
      (∀ j, (G.childA j).disc.doublePoints = ∅) ∧
      (∀ j, (G.childB j).disc.doublePoints = ∅) ∧
      (∀ j l, Disjoint (Set.range (G.childA j).disc.framing) (Set.range (G.childB l).disc.framing)) ∧
      Disjoint G.carrier
        (torusChordMap '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 / 64 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ∧
      (∀ z ∈ G.carrier,
        |(euc4ToEuc2Prod z).1 1| ≤ 1 / 256 → |(euc4ToEuc2Prod z).2 1| ≤ 1 / 256 →
        ((euc4ToEuc2Prod z).1 0 - 1) + ((euc4ToEuc2Prod z).2 0 - 1) < -(1 / 2 : ℝ)) := by
  obtain ⟨S, hGenus, hTorus, hSBall, hSRad, hSHole, hSHalf⟩ :=
    exists_genusOne_modelStage_radial_bound_ball_two_A3
  obtain ⟨bA, CA, hMapA, hInjA, hDPA, hRadA, hBallA, hSepA⟩ :=
    exists_euclidean_framed_basisA_cap_ball_two_A3
  obtain ⟨bB, CB, hMapB, hInjB, hDPB, hRadB, hBallB, hSepB⟩ :=
    exists_euclidean_framed_basisB_cap_radial_ball_two_A3
  have hSubA : ∀ j : Fin S.toThickened.genus, bA = S.toThickened.basisA j := fun j => by
    have hj : j = (0 : Fin 1).cast hGenus.symm := by ext; have := j.isLt; omega
    subst hj
    have hEqMap : bA.map = (S.toThickened.basisA ((0 : Fin 1).cast hGenus.symm)).map := by
      funext p; simp only [hMapA, S.basisA_eq, hTorus, id_eq]
    generalize h : S.toThickened.basisA ((0 : Fin 1).cast hGenus.symm) = b'
    rw [h] at hEqMap; cases bA; cases b'; cases hEqMap; rfl
  have hSubB : ∀ j : Fin S.toThickened.genus, bB = S.toThickened.basisB j := fun j => by
    have hj : j = (0 : Fin 1).cast hGenus.symm := by ext; have := j.isLt; omega
    subst hj
    have hEqMap : bB.map = (S.toThickened.basisB ((0 : Fin 1).cast hGenus.symm)).map := by
      funext p; simp only [hMapB, S.basisB_eq, hTorus, id_eq]
    generalize h : S.toThickened.basisB ((0 : Fin 1).cast hGenus.symm) = b'
    rw [h] at hEqMap; cases bB; cases b'; cases hEqMap; rfl
  let capA : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisA j) :=
    fun j => hSubA j ▸ CA
  let capB : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisB j) :=
    fun j => hSubB j ▸ CB
  have hCapA_eq : ∀ j, (capA j).disc.framing = CA.disc.framing := fun j => by
    dsimp only [capA]; cases hSubA j; rfl
  have hCapB_eq : ∀ j, (capB j).disc.framing = CB.disc.framing := fun j => by
    dsimp only [capB]; cases hSubB j; rfl
  have hCapA_dp : ∀ j, (capA j).disc.doublePoints = CA.disc.doublePoints := fun j => by
    dsimp only [capA]; cases hSubA j; rfl
  have hCapB_dp : ∀ j, (capB j).disc.doublePoints = CB.disc.doublePoints := fun j => by
    dsimp only [capB]; cases hSubB j; rfl
  have hA_disj : ∀ j, Disjoint
      ((capA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) S.toThickened.thickening :=
    fun j => Set.disjoint_left.mpr fun z hzA hzS => by
      rw [hCapA_eq j] at hzA
      exact not_lt_of_ge (hSRad z hzS) (hRadA z hzA)
  have hB_disj : ∀ j, Disjoint
      ((capB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) S.toThickened.thickening :=
    fun j => Set.disjoint_left.mpr fun z hzB hzS => by
      rw [hCapB_eq j] at hzB
      exact not_lt_of_ge (hSRad z hzS) (hRadB z hzB)
  let G := smoothModelGropeOne_of_basis_caps S capA capB hA_disj hB_disj
  have hGcar : G.carrier = S.toThickened.thickening ∪
      ((⋃ j, Set.range (capA j).disc.framing) ∪ (⋃ j, Set.range (capB j).disc.framing)) :=
    smoothModelGropeOne_of_basis_caps_carrier S capA capB hA_disj hB_disj
  have hHolePos : ∀ z ∈ torusChordMap '' {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1 / 64 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1},
      0 < (euc4ToEuc2Prod z).1 0 ∧ 0 < (euc4ToEuc2Prod z).2 0 := by
    rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
    have hq (i : Fin 2) : |(euc4ToEuc2Prod w).1 i| < 1 / 64 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((euc4ToEuc2Prod w).1) i).trans_lt hw1
    have hv (i : Fin 2) : |(euc4ToEuc2Prod w).2 i| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((euc4ToEuc2Prod w).2) i).trans hw2
    have hsq (i : Fin 2) : (euc4ToEuc2Prod w).1 i ^ 2 < (1 / 64 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [hq i, abs_nonneg ((euc4ToEuc2Prod w).1 i)]
    simp only [torusChordMap, torusThickMap, chordS1, euc4ToEuc2Prod_euc2ProdToEuc4,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    constructor
    · exact mul_pos (by linarith [(abs_le.mp (hv 0)).1]) (by linarith [hsq 0])
    · exact mul_pos (by linarith [(abs_le.mp (hv 1)).1]) (by linarith [hsq 1])
  refine ⟨G, hGenus, ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j l => ?_, ?_, ?_⟩
  · rw [hGcar]
    refine union_subset hSBall (union_subset (iUnion_subset fun j => ?_) (iUnion_subset fun j => ?_))
    · rw [hCapA_eq j]; exact hBallA
    · rw [hCapB_eq j]; exact hBallB
  · change Injective (capA j).disc.framing; rw [hCapA_eq j]; exact hInjA
  · change Injective (capB j).disc.framing; rw [hCapB_eq j]; exact hInjB
  · change (capA j).disc.doublePoints = ∅; rw [hCapA_dp j]; exact hDPA
  · change (capB j).disc.doublePoints = ∅; rw [hCapB_dp j]; exact hDPB
  · change Disjoint (Set.range (capA j).disc.framing) (Set.range (capB l).disc.framing)
    rw [hCapA_eq j, hCapB_eq l]
    refine Set.disjoint_left.mpr fun z hzA hzB => ?_
    obtain ⟨hAB | hAB, _⟩ := hSepA z hzA
    · linarith [(hSepB z hzB).1]
    · linarith [(hSepB z hzB).2.1]
  · rw [hGcar]
    refine Disjoint.union_left hSHole (Disjoint.union_left (disjoint_iUnion_left.mpr fun j => ?_)
      (disjoint_iUnion_left.mpr fun j => ?_))
    · rw [hCapA_eq j]
      exact Set.disjoint_left.mpr fun z hzA hzH => by linarith [(hSepA z hzA).2, (hHolePos z hzH).2]
    · rw [hCapB_eq j]
      exact Set.disjoint_left.mpr fun z hzB hzH => by linarith [(hSepB z hzB).2.2, (hHolePos z hzH).1]
  · intro z hz hz1 hz2
    rw [hGcar] at hz
    rcases hz with hzS | (hzA | hzB)
    · exact hSHalf z hzS hz1 hz2
    · rcases mem_iUnion.mp hzA with ⟨j, hzA⟩
      rw [hCapA_eq j] at hzA
      have hBall := mem_ball_zero_iff.mp (hBallA hzA)
      have hz0 : (euc4ToEuc2Prod z).1 0 < 2 := by
        have h1 : |(euc4ToEuc2Prod z).1 0| ≤ ‖z‖ := by
          have : (euc4ToEuc2Prod z).1 0 = z 0 := rfl
          rw [this]; exact Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z 0
        linarith [(abs_le.mp h1).2]
      linarith [(hSepA z hzA).2]
    · rcases mem_iUnion.mp hzB with ⟨j, hzB⟩
      rw [hCapB_eq j] at hzB
      obtain ⟨_, hy, hx0⟩ := hSepB z hzB
      have hz20 : (euc4ToEuc2Prod z).2 0 ≤ 17 / 16 :=
        ((abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 0).trans hy)).2)
      linarith

end EuclideanHeightOneModel

#print axioms exists_euclidean_framed_basisA_cap_ball_two_A3
#print axioms exists_euclidean_framed_basisB_cap_radial_ball_two_A3
#print axioms exists_genusOne_modelStage_radial_bound_ball_two_A3
#print axioms exists_euclidean_height1_modelGrope_ball_two_A3

end Poincare4DModern.Core
