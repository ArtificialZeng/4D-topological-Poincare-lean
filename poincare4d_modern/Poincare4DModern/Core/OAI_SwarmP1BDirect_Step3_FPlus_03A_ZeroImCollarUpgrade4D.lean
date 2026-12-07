import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_02_Sub1BCReduction4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_02_ZeroImCollarAndLift4D

/-!
# Pillar 1B Direct V2 Step 3A — Zero-Im Outer-Collar Upgrade & Torus Swap
(`OAI_SwarmP1BDirect_Step3_FPlus_03A_ZeroImCollarUpgrade4D`)

Provides the exact collar standardization bridge needed to attach `SmoothModelSurfaceStage4D` and
`SmoothModelGrope4D` children cleanly to an OAI parent stage `S_par` (and its basis-swapped twin
`S_par.swapBasis`) for `step1_exterior_TMinus_with_kept_GA`:
1. **`fplus_torusSwapAB4D_extBasis`**: `torusSwapAB4D` swaps `extBasisModel4D side ∘ collarLinMap Λ`
   to `extBasisModel4D (!side) ∘ collarLinMap Λ` verbatim on `{1/2 ≤ ‖u‖ ≤ 1, |v₀| ≤ 1}`.
2. **`fplus_extPolarCollarMap_props_anyDelta`**: strengthens smoothness, bijective `fderiv`, and
   global injectivity of `p1bStep3A_extPolarCollarMap η δ ρ Λ sgn` to hold for **any** `0 < δ ≤ η / 8`
   and `0 < ρ < η / 32` (removing the `ρ < δ / 8` coupling between `ρ` and `η_col`!).
3. **`fplus_oaiStage_upgrade_extCollar`**: upgrades ANY `S_ch` from
   `p1bStep3_oaiStage_to_smoothModelSurface` via `SmoothModelSurfaceStage4D.replaceOuterBase` to
   `S_ext : SmoothModelSurfaceStage4D b_ch` (SAME boundary `b_ch`, IDENTICAL `basisA`/`basisB`/`torusMap`!),
   agreeing identically with `S_par.torusMap j_par ∘ extBasisModel4D side ∘ collarLinMap Λ` on
   `1 - δ_col / 4 ≤ ‖p.1‖ ≤ 1`, staying inside `Φ '' (r_ch.chart '' (r_ch.sites.surface ×ˢ closedBall 0 (4 * ρ_tor)))`,
   and preserving exact `w.im = 0 ↔ v₁ = 0` nonzero-shift core avoidance!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — `torusSwapAB4D` on `extBasisModel4D ∘ collarLinMap` -/

section TorusSwapExtBasis

lemma fplus_torusSwapAB4D_extBasis {Λ : ℝ} (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2)
    (side : Bool) {z : Euc4}
    (hu_lo : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (hu_hi : ‖(euc4ToEuc2Prod z).1‖ ≤ 1)
    (hv0 : |(euc4ToEuc2Prod z).2 0| ≤ 1) :
    torusSwapAB4D (extBasisModel4D side (collarLinMap Λ z)) =
      extBasisModel4D (!side) (collarLinMap Λ z) := by
  set u := (euc4ToEuc2Prod z).1
  set w := (euc4ToEuc2Prod z).2
  have hu_pos : 0 < ‖u‖ := by linarith
  let dir : Euc2 := ‖u‖⁻¹ • u
  have hdir1 : ‖dir‖ = 1 := by
    dsimp [dir]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
  let r_cl : ℝ := 1 - Λ * (1 - ‖u‖)
  have hrcl_pos : 0 < r_cl := by dsimp [r_cl]; nlinarith
  have hrcl_ge : 3 / 4 ≤ r_cl := by dsimp [r_cl]; nlinarith
  have hrcl_le : r_cl ≤ 1 := by dsimp [r_cl]; nlinarith
  have hcl_eq : collarLinMap Λ z = euc2ProdToEuc4 (r_cl • dir, w) := by
    unfold collarLinMap; dsimp only [r_cl, dir, u, w]; rw [smul_smul]
  have hnorm_cl : ‖r_cl • dir‖ = r_cl := by
    rw [norm_smul, Real.norm_of_nonneg hrcl_pos.le, hdir1, mul_one]
  let cross : Euc2 := rotAngle2D (w 0 / 8) torusAntiE0
  have hcross1 : ‖cross‖ = 1 := by dsimp [cross]; rw [norm_rotAngle2D, norm_torusAntiE0]
  have hamp_pos : 0 < 2 - r_cl := by linarith [hrcl_le]
  have hamp_lt : 2 - r_cl < 3 / 2 := by linarith [hrcl_ge]
  have hcross_x : cross 0 ≤ -(1 / 2) := by
    dsimp only [cross]; rw [rotAngle2D_torusAntiE0]; simp only [Matrix.cons_val_zero]
    have hcos := Real.one_sub_sq_div_two_le_cos (x := w 0 / 8)
    have hsq : (w 0 / 8) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs]
      have habs : |w 0 / 8| ≤ 1 / 8 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      nlinarith [abs_nonneg (w 0 / 8)]
    linarith
  have hcross_far : (1 : ℝ) ≤ ‖cross - torusBaseE0‖ ^ 2 := by
    rw [euc2_norm_sq_expand]
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    nlinarith [sq_nonneg (cross 1)]
  rw [hcl_eq]
  cases side
  · simp only [extBasisModel4D, euc4ToEuc2Prod_euc2ProdToEuc4, hnorm_cl, Bool.false_eq_true,
      Bool.not_false, ↓reduceIte]
    rw [smul_smul, inv_mul_cancel₀ hrcl_pos.ne', one_smul]
    have hv_lt : ‖(2 - r_cl) • rotAngle2D (w 1 / 8) torusBaseE0‖ < 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hamp_pos.le, norm_rotAngle2D, norm_torusBaseE0, mul_one]
      exact hamp_lt
    change torusSwapAB4DWithSign 1 (torusThickMap dir cross ((2 - r_cl) • rotAngle2D (w 1 / 8) torusBaseE0)) = _
    rw [torusSwapAB4DWithSign_apply hdir1 hcross1 hv_lt]
    have hchi : torusSwapChi dir cross = 1 :=
      torusSwapChi_eq_one (by nlinarith [sq_nonneg ‖dir - torusBaseE0‖])
    rw [hchi, one_mul, mul_one]
    congr 1
    ext i; fin_cases i <;>
      simp [rotAngle2D, Real.cos_pi, Real.sin_pi, torusBaseE0, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one]
  · simp only [extBasisModel4D, euc4ToEuc2Prod_euc2ProdToEuc4, hnorm_cl, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    rw [smul_smul, inv_mul_cancel₀ hrcl_pos.ne', one_smul]
    have hv_lt : ‖(2 - r_cl) • rotAngle2D (w 1 / 8) torusAntiE0‖ < 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hamp_pos.le, norm_rotAngle2D, norm_torusAntiE0, mul_one]
      exact hamp_lt
    change torusSwapAB4DWithSign 1 (torusThickMap cross dir ((2 - r_cl) • rotAngle2D (w 1 / 8) torusAntiE0)) = _
    rw [torusSwapAB4DWithSign_apply hcross1 hdir1 hv_lt]
    have hchi : torusSwapChi cross dir = 1 :=
      torusSwapChi_eq_one (by nlinarith [sq_nonneg ‖dir - torusBaseE0‖])
    rw [hchi, one_mul, mul_one]
    congr 1
    ext i; fin_cases i <;>
      simp [rotAngle2D, Real.cos_pi, Real.sin_pi, torusBaseE0, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one]

end TorusSwapExtBasis

/-! ## Section 2 — Uncoupled `extPolarCollarMap` Injectivity & Normal-Scale Blend `scaleV` -/

section UncoupledExtPolarAndScaleV

private lemma fplus_cos_eighth_ge {v : ℝ} (hv : |v| ≤ 3 / 2) : 7 / 8 ≤ Real.cos (v / 8) := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := v / 8)
  have hv2 : v ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by rw [← sq_abs v]; nlinarith [abs_nonneg v]
  nlinarith

private lemma fplus_sin_eighth_inj {v₁ v₂ : ℝ} (h1 : |v₁| ≤ 3 / 2) (h2 : |v₂| ≤ 3 / 2)
    (heq : Real.sin (v₁ / 8) = Real.sin (v₂ / 8)) : v₁ = v₂ := by
  have hlt1 : |v₁ / 8| < Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [Real.two_le_pi]
  have hlt2 : |v₂ / 8| < Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [Real.two_le_pi]
  have h := Real.strictMonoOn_sin.injOn
    (show v₁ / 8 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [(abs_lt.mp hlt1).1], by linarith [(abs_lt.mp hlt1).2]⟩)
    (show v₂ / 8 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [(abs_lt.mp hlt2).1], by linarith [(abs_lt.mp hlt2).2]⟩)
    heq
  linarith

set_option maxHeartbeats 1200000 in
/-- Global injectivity, smoothness, and bijective `fderiv` of `p1bStep3A_extPolarCollarMap η δ ρ Λ sgn`
for **any** `0 < δ ≤ η / 8` and `0 < ρ < η / 32` (NO `ρ < δ / 8` coupling needed!). -/
theorem fplus_extPolarCollarMap_props_anyDelta {η δ ρ Λ sgn C : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8)
    (hρ0 : 0 < ρ) (hρ_η : ρ < η / 32) (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) (hsgn : |sgn| = 1)
    (hC_pos : 0 < C) (hC_bd : ∀ r : ℝ, |deriv (p1bStep3_collarChi η) r| ≤ C)
    (hρC : ρ * C ≤ 1 / 4) :
    let U : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 + 1 / 4 ∧ |(euc4ToEuc2Prod z).2 1| < 3 / 2}
    IsOpen U ∧
    ContDiffOn ℝ ∞ (p1bStep3A_extPolarCollarMap η δ ρ Λ sgn) U ∧
    (∀ z ∈ U, Function.Bijective (fderiv ℝ (p1bStep3A_extPolarCollarMap η δ ρ Λ sgn) z)) ∧
    InjOn (p1bStep3A_extPolarCollarMap η δ ρ Λ sgn)
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ |(euc4ToEuc2Prod z).2 1| ≤ 3 / 2} := by
  intro U
  have hδ8 : δ ≤ 1 / 8 := by linarith
  have hρ16 : ρ ≤ 1 / 16 := by linarith
  have hρ_rad : ρ < (1 - η / 2) / 2 := by linarith
  have hsgn_ne : sgn ≠ 0 := by intro h; rw [h, abs_zero] at hsgn; norm_num at hsgn
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
      (isOpen_lt (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4SndCLM.continuous))
        continuous_const)
  obtain ⟨hUp_open, hp_cd, hp_bij, hp_inj⟩ :=
    p1bStep3_polarCollarMap_contDiff_bij_inj hη0 (by linarith) hρ0 hsgn hC_pos hC_bd hρC hρ_rad
  obtain ⟨hRN_cd, hRN_bij, hRN_inj⟩ :=
    p1bStep3A_extRadNorm2D_props hδ0 hδ8 hρ0 hρ16 hΛ0 hΛ2 hsgn
  have hrn_pos : ∀ r v₁, 1 - η / 4 ≤ r → r ≤ 1 + 1 / 4 → |v₁| ≤ 3 / 2 →
      0 < (p1bStep3A_extRadNorm2D δ ρ Λ sgn r v₁).1 := by
    intro r v₁ hr_lo hr_hi _
    have hc := p1bStep3A_extChi_mem_Icc δ r
    have hamp : p1bStep3A_extAmp δ Λ r ≤ 2 := by
      unfold p1bStep3A_extAmp
      have hχΛ : p1bStep3A_extChi δ r * Λ ≤ 1 / 2 := by nlinarith [hc.1, hc.2, hΛ0, hΛ2]
      have hnn : 0 ≤ p1bStep3A_extChi δ r * Λ := mul_nonneg hc.1 hΛ0.le
      nlinarith [hχΛ, hnn, hr_lo, hr_hi, hη1]
    have hamp_nn : 0 ≤ p1bStep3A_extAmp δ Λ r := by
      linarith [p1bStep3A_extRadNorm2D_amp_pos (δ := δ) (r := r) hΛ0 hΛ2 (by linarith)]
    change 0 < (1 - p1bStep3A_extChi δ r) * r + p1bStep3A_extChi δ r -
      ρ * p1bStep3A_extAmp δ Λ r * Real.cos (v₁ / 8)
    have hbase : 1 - η / 4 ≤ (1 - p1bStep3A_extChi δ r) * r + p1bStep3A_extChi δ r := by
      nlinarith [hc.1, hc.2, hr_lo, hη1]
    have hρa : ρ * p1bStep3A_extAmp δ Λ r ≤ 1 / 8 := by nlinarith [hρ0, hρ16, hamp, hamp_nn]
    have hsub : ρ * p1bStep3A_extAmp δ Λ r * Real.cos (v₁ / 8) ≤ ρ * p1bStep3A_extAmp δ Λ r :=
      mul_le_of_le_one_right (mul_nonneg hρ0.le hamp_nn) (Real.cos_le_one _)
    linarith [hη1]
  have hRN_inj_wide : ∀ r₁ r₂ v₁ v₂ : ℝ, 1 - η / 4 ≤ r₁ → r₁ ≤ 1 → 1 - η / 4 ≤ r₂ → r₂ ≤ 1 →
      |v₁| ≤ 3 / 2 → |v₂| ≤ 3 / 2 →
      p1bStep3A_extRadNorm2D δ ρ Λ sgn r₁ v₁ = p1bStep3A_extRadNorm2D δ ρ Λ sgn r₂ v₂ →
      r₁ = r₂ ∧ v₁ = v₂ := by
    intro r₁ r₂ v₁ v₂ hr1_lo hr1_hi hr2_lo hr2_hi hv1 hv2 hEq
    have hmix : ∀ a₁ a₂ b₁ b₂ : ℝ, 1 - δ ≤ a₁ → a₁ ≤ 1 → a₂ < 1 - δ →
        |b₁| ≤ 3 / 2 → |b₂| ≤ 3 / 2 →
        p1bStep3A_extRadNorm2D δ ρ Λ sgn a₁ b₁ = p1bStep3A_extRadNorm2D δ ρ Λ sgn a₂ b₂ → False := by
      intro a₁ a₂ b₁ b₂ ha1_lo ha1_hi ha2_lt hb1 hb2 hE
      have hchi2 : p1bStep3A_extChi δ a₂ = 0 := p1bStep3A_extChi_zero hδ0 (by linarith)
      have hamp2 : p1bStep3A_extAmp δ Λ a₂ = 1 := by unfold p1bStep3A_extAmp; rw [hchi2]; ring
      have hW := congrArg Prod.snd hE
      have hR := congrArg Prod.fst hE
      have hsin_eq : p1bStep3A_extAmp δ Λ a₁ * Real.sin (b₁ / 8) = Real.sin (b₂ / 8) := by
        unfold p1bStep3A_extRadNorm2D at hW
        have h0 := mul_left_cancel₀ hsgn_ne hW
        rw [hamp2, mul_one] at h0
        exact mul_left_cancel₀ hρ0.ne' (by linarith)
      have hc1 := p1bStep3A_extChi_mem_Icc δ a₁
      have ha1_ge : 1 ≤ p1bStep3A_extAmp δ Λ a₁ := by
        unfold p1bStep3A_extAmp; nlinarith [mul_nonneg hc1.1 hΛ0.le, ha1_hi]
      have hc1_ge : 7 / 8 ≤ Real.cos (b₁ / 8) := fplus_cos_eighth_ge hb1
      have hc2_ge : 7 / 8 ≤ Real.cos (b₂ / 8) := fplus_cos_eighth_ge hb2
      have hdiff_sq : (p1bStep3A_extAmp δ Λ a₁ * Real.cos (b₁ / 8) - Real.cos (b₂ / 8)) *
          (p1bStep3A_extAmp δ Λ a₁ * Real.cos (b₁ / 8) + Real.cos (b₂ / 8)) =
          (p1bStep3A_extAmp δ Λ a₁ - 1) * (p1bStep3A_extAmp δ Λ a₁ + 1) := by
        have hcs1 := Real.cos_sq_add_sin_sq (b₁ / 8)
        have hcs2 := Real.cos_sq_add_sin_sq (b₂ / 8)
        have hs_sq : (p1bStep3A_extAmp δ Λ a₁ * Real.sin (b₁ / 8)) ^ 2 = Real.sin (b₂ / 8) ^ 2 := by
          rw [hsin_eq]
        linear_combination p1bStep3A_extAmp δ Λ a₁ ^ 2 * hcs1 - hcs2 - hs_sq
      have hsum_ge : (7 / 8 : ℝ) * (p1bStep3A_extAmp δ Λ a₁ + 1) ≤
          p1bStep3A_extAmp δ Λ a₁ * Real.cos (b₁ / 8) + Real.cos (b₂ / 8) := by
        nlinarith [ha1_ge, hc1_ge, hc2_ge]
      have hdiff_le : p1bStep3A_extAmp δ Λ a₁ * Real.cos (b₁ / 8) - Real.cos (b₂ / 8) ≤
          (8 / 7 : ℝ) * (p1bStep3A_extAmp δ Λ a₁ - 1) := by
        nlinarith [hdiff_sq, hsum_ge, ha1_ge]
      have hR2 : (p1bStep3A_extRadNorm2D δ ρ Λ sgn a₂ b₂).1 = a₂ - ρ * Real.cos (b₂ / 8) := by
        unfold p1bStep3A_extRadNorm2D; rw [hchi2, hamp2]; ring
      have hR1 : (p1bStep3A_extRadNorm2D δ ρ Λ sgn a₁ b₁).1 =
          1 - (1 - p1bStep3A_extChi δ a₁) * (1 - a₁) - ρ * (p1bStep3A_extAmp δ Λ a₁ * Real.cos (b₁ / 8)) := by
        unfold p1bStep3A_extRadNorm2D; ring
      have hρa : ρ * (p1bStep3A_extAmp δ Λ a₁ * Real.cos (b₁ / 8) - Real.cos (b₂ / 8)) ≤
          p1bStep3A_extChi δ a₁ * (1 - a₁) := by
        have h1' : ρ * (p1bStep3A_extAmp δ Λ a₁ * Real.cos (b₁ / 8) - Real.cos (b₂ / 8)) ≤
            ρ * ((8 / 7 : ℝ) * (p1bStep3A_extAmp δ Λ a₁ - 1)) := mul_le_mul_of_nonneg_left hdiff_le hρ0.le
        have ha_sub : p1bStep3A_extAmp δ Λ a₁ - 1 = p1bStep3A_extChi δ a₁ * Λ * (1 - a₁) := by
          unfold p1bStep3A_extAmp; ring
        rw [ha_sub] at h1'
        have hρΛ : ρ * ((8 / 7 : ℝ) * Λ) ≤ 1 := by nlinarith [hρ0, hρ16, hΛ0, hΛ2]
        have hnn : 0 ≤ p1bStep3A_extChi δ a₁ * (1 - a₁) := mul_nonneg hc1.1 (by linarith)
        nlinarith [h1', hρΛ, hnn]
      rw [hR1, hR2] at hR; linarith
    by_cases h1 : 1 - δ ≤ r₁
    · by_cases h2 : 1 - δ ≤ r₂
      · exact hRN_inj r₁ r₂ v₁ v₂ h1 hr1_hi h2 hr2_hi hv1 hv2 hEq
      · exact False.elim (hmix r₁ r₂ v₁ v₂ h1 hr1_hi (lt_of_not_ge h2) hv1 hv2 hEq)
    · by_cases h2 : 1 - δ ≤ r₂
      · exact False.elim (hmix r₂ r₁ v₂ v₁ h2 hr2_hi (lt_of_not_ge h1) hv2 hv1 hEq.symm)
      · have hchi1 : p1bStep3A_extChi δ r₁ = 0 := p1bStep3A_extChi_zero hδ0 (by linarith [not_le.mp h1])
        have hchi2 : p1bStep3A_extChi δ r₂ = 0 := p1bStep3A_extChi_zero hδ0 (by linarith [not_le.mp h2])
        have hamp1 : p1bStep3A_extAmp δ Λ r₁ = 1 := by unfold p1bStep3A_extAmp; rw [hchi1]; ring
        have hamp2 : p1bStep3A_extAmp δ Λ r₂ = 1 := by unfold p1bStep3A_extAmp; rw [hchi2]; ring
        have hW := congrArg Prod.snd hEq; have hR := congrArg Prod.fst hEq
        have hv : v₁ = v₂ := by
          unfold p1bStep3A_extRadNorm2D at hW
          have h0 := mul_left_cancel₀ hsgn_ne hW
          simp only [hamp1, hamp2, mul_one] at h0
          exact fplus_sin_eighth_inj hv1 hv2 (mul_left_cancel₀ hρ0.ne' h0)
        subst hv
        dsimp only [p1bStep3A_extRadNorm2D] at hR; rw [hchi1, hchi2, hamp1, hamp2] at hR
        exact ⟨by linarith, rfl⟩
  have hsm_bij : ∀ z ∈ U, ContDiffAt ℝ ∞ (p1bStep3A_extPolarCollarMap η δ ρ Λ sgn) z ∧
      Function.Bijective (fderiv ℝ (p1bStep3A_extPolarCollarMap η δ ρ Λ sgn) z) := by
    intro z hz
    by_cases hin : ‖(euc4ToEuc2Prod z).1‖ < 1 - δ / 2
    · have hopen : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < 1 - δ / 2} :=
        isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const
      have hev : p1bStep3A_extPolarCollarMap η δ ρ Λ sgn =ᶠ[𝓝 z] p1bStep3_polarCollarMap η ρ sgn :=
        Filter.eventually_of_mem (hopen.mem_nhds hin) fun q hq => p1bStep3A_extPolarCollarMap_eq_polar hq.le
      exact ⟨(hp_cd.contDiffAt (hUp_open.mem_nhds hz.2)).congr_of_eventuallyEq hev,
        by rw [hev.fderiv_eq]; exact hp_bij z hz.2⟩
    · have hgt : 1 - δ < ‖(euc4ToEuc2Prod z).1‖ := by linarith [not_lt.mp hin]
      let F2 : ℝ × ℝ → ℝ × ℝ := fun p => p1bStep3A_extRadNorm2D δ ρ Λ sgn p.1 p.2
      let G : Euc4 → complexTwoSpace := fun q =>
        let u := (euc4ToEuc2Prod q).1
        let v := (euc4ToEuc2Prod q).2
        let rn := F2 (‖u‖, v 1)
        ((rn.1 / ‖u‖) • euc2ToComplex_A9 u, ⟨(ρ / 8) * v 0, rn.2⟩)
      have hopen : IsOpen {q : Euc4 | 1 - δ < ‖(euc4ToEuc2Prod q).1‖} :=
        isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
      have hev : p1bStep3A_extPolarCollarMap η δ ρ Λ sgn =ᶠ[𝓝 z] G :=
        Filter.eventually_of_mem (hopen.mem_nhds hgt) fun q hq =>
          p1bStep3A_extPolarCollarMap_eq_outer hη0 hδ0 hδ_η hδ8 hq.le
      have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
      have hu_ne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_ne_zero_iff.mp hpos.ne'
      have hnorm_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) z :=
        (contDiffAt_norm ℝ hu_ne).comp z euc4FstCLM.contDiff.contDiffAt
      have hv0_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2 0) z :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffAt
      have hv1_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2 1) z :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffAt
      have hF2_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)) z :=
        hRN_cd.contDiffAt.comp z (hnorm_cd.prodMk hv1_cd)
      have hG_cd : ContDiffAt ℝ ∞ G z := by
        have h1 : ContDiffAt ℝ ∞ (fun q : Euc4 => (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1 /
            ‖(euc4ToEuc2Prod q).1‖) z :=
          (contDiffAt_fst.comp z hF2_cd).div hnorm_cd hpos.ne'
        have h1c : ContDiffAt ℝ ∞ (fun q : Euc4 => (G q).1) z :=
          h1.smul (euc2ToComplex_A9.toContinuousLinearEquiv.contDiff.comp euc4FstCLM.contDiff).contDiffAt
        have h2c : ContDiffAt ℝ ∞ (fun q : Euc4 => (G q).2) z := by
          have hEq2 : (fun q : Euc4 => (G q).2) = fun q =>
              Complex.ofRealCLM ((ρ / 8) * (euc4ToEuc2Prod q).2 0) +
                Complex.ofRealCLM (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).2 * Complex.I := by
            funext q; apply Complex.ext <;> simp [G]
          rw [hEq2]
          exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_const.mul hv0_cd)).add
            ((Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_snd.comp z hF2_cd)).mul contDiffAt_const)
        exact h1c.prodMk h2c
      refine ⟨hG_cd.congr_of_eventuallyEq hev, ?_⟩
      rw [hev.fderiv_eq]
      have hG_diff : DifferentiableAt ℝ G z := hG_cd.differentiableAt (by simp)
      set u₀ := (euc4ToEuc2Prod z).1; set v₀ := (euc4ToEuc2Prod z).2; set r₀ := ‖u₀‖
      have hrn1_pos : 0 < (F2 (r₀, v₀ 1)).1 := hrn_pos r₀ (v₀ 1) (by linarith) hz.1.le hz.2.le
      have hF2_bij_z : Function.Bijective (fderiv ℝ F2 (r₀, v₀ 1)) := hRN_bij r₀ (v₀ 1) hgt.le hz.1.le hz.2.le
      have hnorm_hd_fn : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : E},
          x ≠ 0 → HasFDerivAt (fun w : E => ‖w‖) ((‖x‖⁻¹ : ℝ) • innerSL ℝ x) x := by
        intro E _ _ x hx
        have hpx : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hsq : HasFDerivAt (fun w : E => @inner ℝ _ _ w w) ((2 : ℝ) • innerSL ℝ x) x := by
          refine ((hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x)).congr_fderiv ?_
          ext v; simp [real_inner_comm v x]; ring
        have hsqrt := (Real.hasDerivAt_sqrt (by rw [real_inner_self_eq_norm_sq]; positivity :
            @inner ℝ _ _ x x ≠ 0)).comp_hasFDerivAt (f := fun w : E => @inner ℝ _ _ w w) x hsq
        have heq_n : (Real.sqrt ∘ fun w : E => @inner ℝ _ _ w w) = fun w : E => ‖w‖ := funext fun w => by
          change Real.sqrt (@inner ℝ _ _ w w) = ‖w‖
          rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg w)]
        rw [heq_n] at hsqrt
        refine hsqrt.congr_fderiv ?_; ext v
        simp only [smul_apply, real_inner_self_eq_norm_sq, Real.sqrt_sq hpx.le, smul_eq_mul]
        field_simp [hpx.ne']
      have hinj_lin : Function.Injective (fderiv ℝ G z) := by
        rw [injective_iff_map_eq_zero]; intro w hw
        set wu := (euc4ToEuc2Prod w).1; set wv := (euc4ToEuc2Prod w).2
        have hre_hd : HasFDerivAt (fun q : Euc4 => (G q).2.re)
            ((ρ / 8) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM)) z := by
          have : (fun q : Euc4 => (G q).2.re) = fun q => (ρ / 8) * (euc4ToEuc2Prod q).2 0 := rfl
          rw [this]; exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM).hasFDerivAt.const_mul (ρ / 8)
        have hre_comp : HasFDerivAt (fun q : Euc4 => (G q).2.re)
            ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).comp (fderiv ℝ G z)) z :=
          (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.comp z hG_diff.hasFDerivAt
        have hwv0 : wv 0 = 0 := by
          have h0 := congrArg (fun L : Euc4 →L[ℝ] ℝ => L w) (hre_hd.unique hre_comp)
          simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, hw, map_zero] at h0
          exact (mul_eq_zero.mp h0).resolve_left (by positivity)
        have hnorm_hd : HasFDerivAt (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖)
            ((r₀⁻¹ • innerSL ℝ u₀).comp euc4FstCLM) z := by
          refine ((hnorm_hd_fn hu_ne).comp z euc4FstCLM.hasFDerivAt).congr_fderiv ?_
          ext q; simp [r₀, u₀, innerSL_apply_apply]
        have hpair_hd : HasFDerivAt (fun q : Euc4 => (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1))
            (((r₀⁻¹ • innerSL ℝ u₀).comp euc4FstCLM).prod ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)) z :=
          hnorm_hd.prodMk ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM).hasFDerivAt
        have hF2_comp_hd := (hRN_cd.differentiable (by simp) (r₀, v₀ 1)).hasFDerivAt.comp z hpair_hd
        have hF2_fst_eq : (fun q : Euc4 => (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1) =ᶠ[𝓝 z]
            fun q => ‖(G q).1‖ := by
          filter_upwards [(hopen.inter hU_open).mem_nhds ⟨hgt, hz⟩] with q hq
          have hq1 : 1 - δ < ‖(euc4ToEuc2Prod q).1‖ := hq.1
          have hpq : 0 < ‖(euc4ToEuc2Prod q).1‖ := by linarith [hq1, hδ8]
          have hfq : 0 < (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1 :=
            hrn_pos _ _ (by linarith [hq1, hδ_η]) hq.2.1.le hq.2.2.le
          dsimp only [G]
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hfq.le hpq.le),
            LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ hpq.ne']
        have hG1_ne : (G z).1 ≠ 0 := by
          rw [← norm_ne_zero_iff, ← hF2_fst_eq.eq_of_nhds]; exact hrn1_pos.ne'
        have hnormG1_hd := (hnorm_hd_fn hG1_ne).comp z ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp z hG_diff.hasFDerivAt)
        have hF2_1_hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z hF2_comp_hd
        have hF2_1_zero : ((fderiv ℝ F2 (r₀, v₀ 1)) (@inner ℝ _ _ u₀ wu / r₀, wv 1)).1 = 0 := by
          have h0 := congrArg (fun L : Euc4 →L[ℝ] ℝ => L w) ((hF2_1_hd.congr_of_eventuallyEq hF2_fst_eq.symm).unique hnormG1_hd)
          have hfst_w : euc4FstCLM w = wu := rfl; have hsnd_w : euc4SndCLM w = wv := rfl
          simpa [u₀, r₀, wu, wv, hw, hfst_w, hsnd_w, innerSL_apply_apply, div_eq_inv_mul] using h0
        have hF2_2_zero : ((fderiv ℝ F2 (r₀, v₀ 1)) (@inner ℝ _ _ u₀ wu / r₀, wv 1)).2 = 0 := by
          have h0 := congrArg (fun L : Euc4 →L[ℝ] ℝ => L w)
            (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z hF2_comp_hd).unique
              ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.comp z hG_diff.hasFDerivAt))
          have hfst_w : euc4FstCLM w = wu := rfl; have hsnd_w : euc4SndCLM w = wv := rfl
          simpa [u₀, r₀, wu, wv, hw, hfst_w, hsnd_w, innerSL_apply_apply, div_eq_inv_mul] using h0
        have hker : (@inner ℝ _ _ u₀ wu / r₀, wv 1) = (0, 0) :=
          hF2_bij_z.1 ((Prod.ext hF2_1_zero hF2_2_zero).trans (map_zero _).symm)
        have hdr0 : @inner ℝ _ _ u₀ wu / r₀ = 0 := congrArg Prod.fst hker
        have hwv1 : wv 1 = 0 := congrArg Prod.snd hker
        have hinv_hd := (hasDerivAt_inv (x := r₀) hpos.ne').hasFDerivAt.comp z hnorm_hd
        have hdiv_eq : (fun q : Euc4 => (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1 /
            ‖(euc4ToEuc2Prod q).1‖) =ᶠ[𝓝 z]
            fun q => (⇑(ContinuousLinearMap.fst ℝ ℝ ℝ) ∘
              (fun p => p1bStep3A_extRadNorm2D δ ρ Λ sgn p.1 p.2) ∘ fun q =>
                (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)) q *
              ((fun y : ℝ => y⁻¹) ∘ fun q => ‖(euc4ToEuc2Prod q).1‖) q :=
          Filter.Eventually.of_forall fun q => div_eq_mul_inv _ _
        have hdiv_hd := (hF2_1_hd.mul hinv_hd).congr_of_eventuallyEq hdiv_eq
        have hsc_zero : fderiv ℝ (fun q : Euc4 => (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1 /
            ‖(euc4ToEuc2Prod q).1‖) z w = 0 := by
          rw [hdiv_hd.fderiv]
          have h2 : r₀⁻¹ * @inner ℝ _ _ u₀ (euc4FstCLM w) = 0 := by
            change r₀⁻¹ * @inner ℝ _ _ u₀ wu = 0; rw [← div_eq_inv_mul]; exact hdr0
          have hinner0 : @inner ℝ _ _ u₀ (euc4FstCLM w) = 0 :=
            (mul_eq_zero.mp h2).resolve_left (inv_ne_zero hpos.ne')
          have hwv1' : (euc4SndCLM w) 1 = 0 := hwv1
          simp [innerSL_apply_apply, hinner0, hwv1', show ((0 : ℝ), (0 : ℝ)) = 0 from rfl]
        have hG1_hd := hdiv_hd.differentiableAt.hasFDerivAt.smul
          (euc2ToComplex_A9.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4FstCLM).hasFDerivAt
        have hwu : wu = 0 := by
          have h0 := congrArg (fun L : Euc4 →L[ℝ] ℂ => L w)
            (hG1_hd.unique ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp z hG_diff.hasFDerivAt))
          simp [hsc_zero, hw] at h0
          rcases h0 with (hF0 | hu0) | hw0
          · exact absurd hF0 hrn1_pos.ne'
          · exact absurd hu0 hu_ne
          · exact hw0
        have hwv : wv = 0 := by ext i; fin_cases i <;> simp [hwv0, hwv1]
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod w]; change euc2ProdToEuc4 (wu, wv) = 0; rw [hwu, hwv]
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      exact ⟨hinj_lin, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [complexTwoSpace])).mp hinj_lin⟩
  have houter_wide : ∀ z : Euc4, 1 - η / 8 ≤ ‖(euc4ToEuc2Prod z).1‖ →
      let u := (euc4ToEuc2Prod z).1; let v := (euc4ToEuc2Prod z).2
      let rn := p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u‖ (v 1)
      p1bStep3A_extPolarCollarMap η δ ρ Λ sgn z = ((rn.1 / ‖u‖) • euc2ToComplex_A9 u, ⟨(ρ / 8) * v 0, rn.2⟩) := by
    intro z hu
    by_cases hle : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ / 2
    · rw [p1bStep3A_extPolarCollarMap_eq_polar hle, p1bStep3_polarCollarMap_eq_outer (by linarith)]
      have hchi1 : p1bStep3_collarChi η ‖(euc4ToEuc2Prod z).1‖ = 1 := p1bStep3_collarChi_one hη0 hu
      have hchi2 : p1bStep3A_extChi δ ‖(euc4ToEuc2Prod z).1‖ = 0 := p1bStep3A_extChi_zero hδ0 hle
      have hrnEq : p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1) =
          p1bStep3_radNorm2D η ρ sgn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1) := by
        unfold p1bStep3A_extRadNorm2D p1bStep3A_extAmp p1bStep3_radNorm2D
        rw [hchi1, hchi2]; simp
      simp only [hrnEq]
    · unfold p1bStep3A_extPolarCollarMap; exact ite_eq_right hle
  have hnorm_lt_wide : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < 1 - η / 8 → |(euc4ToEuc2Prod z).2 1| ≤ 3 / 2 →
      ‖(p1bStep3A_extPolarCollarMap η δ ρ Λ sgn z).1‖ < 1 - η / 8 := by
    intro z hu hv
    rw [p1bStep3A_extPolarCollarMap_eq_polar (by linarith)]
    by_cases hin : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2
    · rw [p1bStep3_polarCollarMap_eq_inner hin, LinearIsometryEquiv.norm_map]; exact hu
    · rw [p1bStep3_polarCollarMap_eq_outer (lt_of_not_ge hin)]
      have hc := p1bStep3_collarChi_mem_Icc η ‖(euc4ToEuc2Prod z).1‖
      have hcg := fplus_cos_eighth_ge hv
      have hrn_p : 0 < (p1bStep3_radNorm2D η ρ sgn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1)).1 := by
        change 0 < ‖(euc4ToEuc2Prod z).1‖ - ρ * p1bStep3_collarChi η ‖(euc4ToEuc2Prod z).1‖ * Real.cos ((euc4ToEuc2Prod z).2 1 / 8)
        have h1 : ρ * p1bStep3_collarChi η ‖(euc4ToEuc2Prod z).1‖ * Real.cos ((euc4ToEuc2Prod z).2 1 / 8) ≤ ρ := by
          have h1a : ρ * p1bStep3_collarChi η ‖(euc4ToEuc2Prod z).1‖ ≤ ρ :=
            mul_le_of_le_one_right hρ0.le hc.2
          exact (mul_le_of_le_one_right (mul_nonneg hρ0.le hc.1) (Real.cos_le_one _)).trans h1a
        linarith [not_le.mp hin, hη1, hρ_η]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hrn_p.le (norm_nonneg _)),
        LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith [not_le.mp hin, hη1] : ‖(euc4ToEuc2Prod z).1‖ ≠ 0)]
      change ‖(euc4ToEuc2Prod z).1‖ - ρ * p1bStep3_collarChi η ‖(euc4ToEuc2Prod z).1‖ * Real.cos _ < 1 - η / 8
      have hnn : 0 ≤ ρ * p1bStep3_collarChi η ‖(euc4ToEuc2Prod z).1‖ * Real.cos ((euc4ToEuc2Prod z).2 1 / 8) :=
        mul_nonneg (mul_nonneg hρ0.le hc.1) (by linarith)
      linarith
  have hnorm_gt_wide : ∀ z : Euc4, 1 - δ / 2 < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
      |(euc4ToEuc2Prod z).2 1| ≤ 3 / 2 → 1 - η / 8 < ‖(p1bStep3A_extPolarCollarMap η δ ρ Λ sgn z).1‖ := by
    intro z hu hu1 hv
    rw [houter_wide z (by linarith)]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hrn_pos _ _ (by linarith) (by linarith) hv).le (norm_nonneg _)),
      LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith : ‖(euc4ToEuc2Prod z).1‖ ≠ 0)]
    have hc := p1bStep3A_extChi_mem_Icc δ ‖(euc4ToEuc2Prod z).1‖
    have hamp_le : p1bStep3A_extAmp δ Λ ‖(euc4ToEuc2Prod z).1‖ ≤ 2 := by
      unfold p1bStep3A_extAmp
      have hχΛ : p1bStep3A_extChi δ ‖(euc4ToEuc2Prod z).1‖ * Λ ≤ 1 / 2 := by nlinarith [hc.1, hc.2, hΛ0, hΛ2]
      have hnn : 0 ≤ p1bStep3A_extChi δ ‖(euc4ToEuc2Prod z).1‖ * Λ := mul_nonneg hc.1 hΛ0.le
      nlinarith [hχΛ, hnn, hu, hu1, hδ8]
    have hamp_nn : 0 ≤ p1bStep3A_extAmp δ Λ ‖(euc4ToEuc2Prod z).1‖ := by
      linarith [p1bStep3A_extRadNorm2D_amp_pos (δ := δ) (r := ‖(euc4ToEuc2Prod z).1‖) hΛ0 hΛ2 (by linarith)]
    change 1 - η / 8 < (1 - p1bStep3A_extChi δ ‖(euc4ToEuc2Prod z).1‖) * ‖(euc4ToEuc2Prod z).1‖ +
      p1bStep3A_extChi δ ‖(euc4ToEuc2Prod z).1‖ -
      ρ * p1bStep3A_extAmp δ Λ ‖(euc4ToEuc2Prod z).1‖ * Real.cos ((euc4ToEuc2Prod z).2 1 / 8)
    have hbase : 1 - δ / 2 < (1 - p1bStep3A_extChi δ ‖(euc4ToEuc2Prod z).1‖) * ‖(euc4ToEuc2Prod z).1‖ +
        p1bStep3A_extChi δ ‖(euc4ToEuc2Prod z).1‖ := by
      have hnn : 0 ≤ p1bStep3A_extChi δ ‖(euc4ToEuc2Prod z).1‖ * (1 - ‖(euc4ToEuc2Prod z).1‖) :=
        mul_nonneg hc.1 (by linarith)
      nlinarith [hu, hnn]
    have hsub : ρ * p1bStep3A_extAmp δ Λ ‖(euc4ToEuc2Prod z).1‖ * Real.cos ((euc4ToEuc2Prod z).2 1 / 8) ≤ 2 * ρ := by
      have h1 : ρ * p1bStep3A_extAmp δ Λ ‖(euc4ToEuc2Prod z).1‖ ≤ 2 * ρ := by nlinarith [hρ0, hamp_le]
      exact (mul_le_of_le_one_right (mul_nonneg hρ0.le hamp_nn) (Real.cos_le_one _)).trans h1
    linarith [hδ_η, hρ_η, hbase, hsub]
  have hinj_wide_both : ∀ z₁ z₂ : Euc4, 1 - η / 8 ≤ ‖(euc4ToEuc2Prod z₁).1‖ → ‖(euc4ToEuc2Prod z₁).1‖ ≤ 1 →
      1 - η / 8 ≤ ‖(euc4ToEuc2Prod z₂).1‖ → ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1 →
      |(euc4ToEuc2Prod z₁).2 1| ≤ 3 / 2 → |(euc4ToEuc2Prod z₂).2 1| ≤ 3 / 2 →
      p1bStep3A_extPolarCollarMap η δ ρ Λ sgn z₁ = p1bStep3A_extPolarCollarMap η δ ρ Λ sgn z₂ → z₁ = z₂ := by
    intro z₁ z₂ h1lo h1hi h2lo h2hi hv1 hv2 hEq
    set u₁ := (euc4ToEuc2Prod z₁).1; set v₁ := (euc4ToEuc2Prod z₁).2
    set u₂ := (euc4ToEuc2Prod z₂).1; set v₂ := (euc4ToEuc2Prod z₂).2
    rw [houter_wide z₁ h1lo, houter_wide z₂ h2lo] at hEq
    have hv0 : v₁ 0 = v₂ 0 := mul_left_cancel₀ (by positivity : ρ / 8 ≠ 0) (congrArg (fun p : complexTwoSpace => p.2.re) hEq)
    have hn1 : ‖((p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u₁‖ (v₁ 1)).1 / ‖u₁‖) • euc2ToComplex_A9 u₁‖ =
        (p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u₁‖ (v₁ 1)).1 := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hrn_pos _ _ (by linarith) (by linarith) hv1).le (norm_nonneg _)),
        LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith : ‖u₁‖ ≠ 0)]
    have hn2 : ‖((p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u₂‖ (v₂ 1)).1 / ‖u₂‖) • euc2ToComplex_A9 u₂‖ =
        (p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u₂‖ (v₂ 1)).1 := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hrn_pos _ _ (by linarith) (by linarith) hv2).le (norm_nonneg _)),
        LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith : ‖u₂‖ ≠ 0)]
    have hpair : p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u₁‖ (v₁ 1) = p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u₂‖ (v₂ 1) :=
      Prod.ext (hn1.symm.trans ((congrArg (fun p : complexTwoSpace => ‖p.1‖) hEq).trans hn2))
        (congrArg (fun p : complexTwoSpace => p.2.im) hEq)
    obtain ⟨hnEq, hv1Eq⟩ := hRN_inj_wide ‖u₁‖ ‖u₂‖ (v₁ 1) (v₂ 1) (by linarith) h1hi (by linarith) h2hi hv1 hv2 hpair
    have h1c := congrArg Prod.fst hEq; dsimp only at h1c; rw [← hnEq, ← hv1Eq] at h1c
    have huEq : u₁ = u₂ := euc2ToComplex_A9.injective
      (smul_right_injective ℂ (div_pos (hrn_pos _ _ (by linarith) (by linarith) hv1) (by linarith)).ne' h1c)
    have hvEq : v₁ = v₂ := by ext i; fin_cases i <;> assumption
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext huEq hvEq]
  have hinj_all : InjOn (p1bStep3A_extPolarCollarMap η δ ρ Λ sgn)
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ |(euc4ToEuc2Prod z).2 1| ≤ 3 / 2} := by
    intro z₁ hz₁ z₂ hz₂ hEq
    by_cases h1 : ‖(euc4ToEuc2Prod z₁).1‖ ≤ 1 - δ / 2
    · by_cases h2 : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1 - δ / 2
      · rw [p1bStep3A_extPolarCollarMap_eq_polar h1, p1bStep3A_extPolarCollarMap_eq_polar h2] at hEq
        exact hp_inj hz₁.2 hz₂.2 hEq
      · by_cases h1ge : 1 - η / 8 ≤ ‖(euc4ToEuc2Prod z₁).1‖
        · exact hinj_wide_both z₁ z₂ h1ge hz₁.1 (by linarith [not_le.mp h2]) hz₂.1 hz₁.2 hz₂.2 hEq
        · exfalso
          have hlt := hnorm_lt_wide z₁ (lt_of_not_ge h1ge) hz₁.2
          have hgt := hnorm_gt_wide z₂ (lt_of_not_ge h2) hz₂.1 hz₂.2
          rw [hEq] at hlt; linarith
    · by_cases h2 : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1 - δ / 2
      · by_cases h2ge : 1 - η / 8 ≤ ‖(euc4ToEuc2Prod z₂).1‖
        · exact hinj_wide_both z₁ z₂ (by linarith [not_le.mp h1]) hz₁.1 h2ge hz₂.1 hz₁.2 hz₂.2 hEq
        · exfalso
          have hlt := hnorm_lt_wide z₂ (lt_of_not_ge h2ge) hz₂.2
          have hgt := hnorm_gt_wide z₁ (lt_of_not_ge h1) hz₁.1 hz₁.2
          rw [hEq] at hgt; linarith
      · exact hinj_wide_both z₁ z₂ (by linarith [not_le.mp h1]) hz₁.1 (by linarith [not_le.mp h2]) hz₂.1 hz₁.2 hz₂.2 hEq
  exact ⟨hU_open, fun z hz => (hsm_bij z hz).1.contDiffWithinAt, fun z hz => (hsm_bij z hz).2, hinj_all⟩

/-- Smooth normal-scale dip `σ(δ_s, r) ∈ [1/2, 1]`: `1` on `r ≤ 1 - δ_s` and `r ≥ 1 - 3 δ_s / 8`,
and `1/2` on `[1 - 7 δ_s / 8, 1 - δ_s / 2]`. -/
def fplus_scaleSigma (δ_s r : ℝ) : ℝ :=
  1 - (1 / 2 : ℝ) *
    Real.smoothTransition ((8 / δ_s) * (r - (1 - δ_s))) *
    Real.smoothTransition ((8 / δ_s) * ((1 - 3 * δ_s / 8) - r))

lemma fplus_scaleSigma_contDiff (δ_s : ℝ) : ContDiff ℝ ∞ (fplus_scaleSigma δ_s) :=
  contDiff_const.sub ((contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))))

lemma fplus_scaleSigma_bounds (δ_s r : ℝ) :
    1 / 2 ≤ fplus_scaleSigma δ_s r ∧ fplus_scaleSigma δ_s r ≤ 1 := by
  have h1 := Real.smoothTransition.nonneg ((8 / δ_s) * (r - (1 - δ_s)))
  have h2 := Real.smoothTransition.le_one ((8 / δ_s) * (r - (1 - δ_s)))
  have h3 := Real.smoothTransition.nonneg ((8 / δ_s) * ((1 - 3 * δ_s / 8) - r))
  have h4 := Real.smoothTransition.le_one ((8 / δ_s) * ((1 - 3 * δ_s / 8) - r))
  unfold fplus_scaleSigma; constructor <;> nlinarith

lemma fplus_scaleSigma_eq_one_of_le {δ_s r : ℝ} (hδ : 0 < δ_s) (hr : r ≤ 1 - δ_s) :
    fplus_scaleSigma δ_s r = 1 := by
  unfold fplus_scaleSigma
  rw [Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))]
  ring

lemma fplus_scaleSigma_eq_one_of_ge {δ_s r : ℝ} (hδ : 0 < δ_s) (hr : 1 - 3 * δ_s / 8 ≤ r) :
    fplus_scaleSigma δ_s r = 1 := by
  unfold fplus_scaleSigma
  rw [Real.smoothTransition.zero_of_nonpos (x := (8 / δ_s) * ((1 - 3 * δ_s / 8) - r))
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))]
  ring

lemma fplus_scaleSigma_eq_half {δ_s r : ℝ} (hδ : 0 < δ_s)
    (hlo : 1 - 7 * δ_s / 8 ≤ r) (hhi : r ≤ 1 - δ_s / 2) :
    fplus_scaleSigma δ_s r = 1 / 2 := by
  unfold fplus_scaleSigma
  have ha : 1 ≤ (8 / δ_s) * (r - (1 - δ_s)) := by
    have : δ_s / 8 ≤ r - (1 - δ_s) := by linarith
    have h1 := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 8 / δ_s by positivity)
    have h2 : (8 / δ_s) * (δ_s / 8) = 1 := by field_simp [hδ.ne']
    linarith
  have hb : 1 ≤ (8 / δ_s) * ((1 - 3 * δ_s / 8) - r) := by
    have : δ_s / 8 ≤ (1 - 3 * δ_s / 8) - r := by linarith
    have h1 := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 8 / δ_s by positivity)
    have h2 : (8 / δ_s) * (δ_s / 8) = 1 := by field_simp [hδ.ne']
    linarith
  rw [Real.smoothTransition.one_of_one_le ha, Real.smoothTransition.one_of_one_le hb]; ring

/-- 4D normal-scale dip `scaleV(u, v) = (u, σ(‖u‖) • v)`. -/
def fplus_scaleV (δ_s : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, fplus_scaleSigma δ_s ‖(euc4ToEuc2Prod z).1‖ • (euc4ToEuc2Prod z).2)

lemma fplus_scaleV_fst (δ_s : ℝ) (z : Euc4) :
    (euc4ToEuc2Prod (fplus_scaleV δ_s z)).1 = (euc4ToEuc2Prod z).1 := by simp [fplus_scaleV]

lemma fplus_scaleV_snd (δ_s : ℝ) (z : Euc4) :
    (euc4ToEuc2Prod (fplus_scaleV δ_s z)).2 = fplus_scaleSigma δ_s ‖(euc4ToEuc2Prod z).1‖ • (euc4ToEuc2Prod z).2 := by
  simp [fplus_scaleV]

lemma fplus_scaleV_eq_id_of_le {δ_s : ℝ} (hδ : 0 < δ_s) {z : Euc4} (hu : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ_s) :
    fplus_scaleV δ_s z = z := by
  unfold fplus_scaleV; rw [fplus_scaleSigma_eq_one_of_le hδ hu, one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]

lemma fplus_scaleV_eq_id_of_ge {δ_s : ℝ} (hδ : 0 < δ_s) {z : Euc4} (hu : 1 - 3 * δ_s / 8 ≤ ‖(euc4ToEuc2Prod z).1‖) :
    fplus_scaleV δ_s z = z := by
  unfold fplus_scaleV; rw [fplus_scaleSigma_eq_one_of_ge hδ hu, one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]

lemma fplus_scaleV_injective (δ_s : ℝ) : Function.Injective (fplus_scaleV δ_s) := by
  intro z₁ z₂ hEq
  have h1 : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
    simpa [fplus_scaleV] using congrArg (fun q => (euc4ToEuc2Prod q).1) hEq
  have h2 : fplus_scaleSigma δ_s ‖(euc4ToEuc2Prod z₁).1‖ • (euc4ToEuc2Prod z₁).2 =
      fplus_scaleSigma δ_s ‖(euc4ToEuc2Prod z₂).1‖ • (euc4ToEuc2Prod z₂).2 := by
    simpa [fplus_scaleV] using congrArg (fun q => (euc4ToEuc2Prod q).2) hEq
  rw [h1] at h2
  have hσ_pos : fplus_scaleSigma δ_s ‖(euc4ToEuc2Prod z₂).1‖ ≠ 0 := by
    linarith [(fplus_scaleSigma_bounds δ_s ‖(euc4ToEuc2Prod z₂).1‖).1]
  have hv := smul_right_injective (Euc 2) hσ_pos h2
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext h1 hv]

lemma fplus_scaleV_contDiff_bij {δ_s : ℝ} (hδ : 0 < δ_s) (hδ4 : δ_s ≤ 1 / 4) :
    ContDiff ℝ ∞ (fplus_scaleV δ_s) ∧
    (∀ z : Euc4, Function.Bijective (fderiv ℝ (fplus_scaleV δ_s) z)) := by
  have hcd_at : ∀ z : Euc4, ContDiffAt ℝ ∞ (fplus_scaleV δ_s) z ∧
      Function.Bijective (fderiv ℝ (fplus_scaleV δ_s) z) := by
    intro z
    by_cases hin : ‖(euc4ToEuc2Prod z).1‖ < 1 - δ_s
    · have hopen : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < 1 - δ_s} :=
        isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const
      have hev : fplus_scaleV δ_s =ᶠ[𝓝 z] id :=
        Filter.eventually_of_mem (hopen.mem_nhds hin) fun q hq => fplus_scaleV_eq_id_of_le hδ hq.le
      exact ⟨contDiffAt_id.congr_of_eventuallyEq hev, by rw [hev.fderiv_eq, fderiv_id]; exact Function.bijective_id⟩
    · have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [not_lt.mp hin, hδ4]
      have hu_ne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_ne_zero_iff.mp hu_pos.ne'
      have hσ_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => fplus_scaleSigma δ_s ‖(euc4ToEuc2Prod q).1‖) z :=
        (fplus_scaleSigma_contDiff δ_s).contDiffAt.comp z
          ((contDiffAt_norm ℝ hu_ne).comp z euc4FstCLM.contDiff.contDiffAt)
      have hcd : ContDiffAt ℝ ∞ (fplus_scaleV δ_s) z :=
        euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
          (euc4FstCLM.contDiff.contDiffAt.prodMk (hσ_cd.smul euc4SndCLM.contDiff.contDiffAt))
      refine ⟨hcd, ?_⟩
      have hdiff := hcd.differentiableAt (by simp)
      have hσ_diff := hσ_cd.differentiableAt (by simp)
      have hinj : Function.Injective (fderiv ℝ (fplus_scaleV δ_s) z) := by
        rw [injective_iff_map_eq_zero]; intro w hw
        have hfst : HasFDerivAt (fun q : Euc4 => (euc4ToEuc2Prod (fplus_scaleV δ_s q)).1)
            (euc4FstCLM.comp (fderiv ℝ (fplus_scaleV δ_s) z)) z :=
          euc4FstCLM.hasFDerivAt.comp z hdiff.hasFDerivAt
        have hfst_id : HasFDerivAt (fun q : Euc4 => (euc4ToEuc2Prod (fplus_scaleV δ_s q)).1) euc4FstCLM z := by
          have : (fun q : Euc4 => (euc4ToEuc2Prod (fplus_scaleV δ_s q)).1) = ⇑euc4FstCLM := funext fun q => fplus_scaleV_fst δ_s q
          rw [this]; exact euc4FstCLM.hasFDerivAt
        have hwu : (euc4ToEuc2Prod w).1 = 0 := by
          have h0 := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L w) (hfst_id.unique hfst)
          change (euc4ToEuc2Prod w).1 = euc4FstCLM (fderiv ℝ (fplus_scaleV δ_s) z w) at h0
          rw [hw, map_zero] at h0; exact h0
        have hsnd : HasFDerivAt (fun q : Euc4 => (euc4ToEuc2Prod (fplus_scaleV δ_s q)).2)
            (euc4SndCLM.comp (fderiv ℝ (fplus_scaleV δ_s) z)) z :=
          euc4SndCLM.hasFDerivAt.comp z hdiff.hasFDerivAt
        have hsnd_prod : HasFDerivAt (fun q : Euc4 => (euc4ToEuc2Prod (fplus_scaleV δ_s q)).2)
            ((fplus_scaleSigma δ_s ‖(euc4ToEuc2Prod z).1‖) • euc4SndCLM +
              (fderiv ℝ (fun q : Euc4 => fplus_scaleSigma δ_s ‖(euc4ToEuc2Prod q).1‖) z).smulRight (euc4ToEuc2Prod z).2) z := by
          have h1 := hσ_diff.hasFDerivAt.smul (euc4SndCLM.hasFDerivAt (x := z))
          have hfun : (fun q : Euc4 => (euc4ToEuc2Prod (fplus_scaleV δ_s q)).2) =
              fun q => fplus_scaleSigma δ_s ‖(euc4ToEuc2Prod q).1‖ • euc4SndCLM q :=
            funext fun q => fplus_scaleV_snd δ_s q
          rw [hfun]; exact h1
        have hσ_w : fderiv ℝ (fun q : Euc4 => fplus_scaleSigma δ_s ‖(euc4ToEuc2Prod q).1‖) z w = 0 := by
          have hnorm_at : DifferentiableAt ℝ (fun u : Euc 2 => ‖u‖) (euc4ToEuc2Prod z).1 :=
            (contDiffAt_norm (n := ∞) ℝ hu_ne).differentiableAt (by simp)
          have hnorm_hd : HasFDerivAt (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖)
              ((fderiv ℝ (fun u : Euc 2 => ‖u‖) (euc4ToEuc2Prod z).1).comp euc4FstCLM) z :=
            hnorm_at.hasFDerivAt.comp z euc4FstCLM.hasFDerivAt
          have hcomp := ((fplus_scaleSigma_contDiff δ_s).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z hnorm_hd
          change (fderiv ℝ (fplus_scaleSigma δ_s ∘ fun q => ‖(euc4ToEuc2Prod q).1‖) z) w = 0
          rw [hcomp.fderiv]
          have hfw : euc4FstCLM w = 0 := hwu
          simp [hfw]
        have hwv : (euc4ToEuc2Prod w).2 = 0 := by
          have h0 := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L w) (hsnd_prod.unique hsnd)
          simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
            ContinuousLinearMap.comp_apply, hσ_w, zero_smul, add_zero, hw, map_zero] at h0
          have hσ_pos : fplus_scaleSigma δ_s ‖(euc4ToEuc2Prod z).1‖ ≠ 0 := by
            linarith [(fplus_scaleSigma_bounds δ_s ‖(euc4ToEuc2Prod z).1‖).1]
          exact smul_eq_zero.mp h0 |>.resolve_left hσ_pos
        have hpair0 : euc4ToEuc2Prod w = (0, 0) := Prod.ext hwu hwv
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod w, hpair0]
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  exact ⟨contDiff_iff_contDiffAt.mpr fun z => (hcd_at z).1, fun z => (hcd_at z).2⟩

end UncoupledExtPolarAndScaleV

/-! ## Section 3 — Upgrading Any OAI Surface Stage to Exact `extBasisModel4D ∘ collarLinMap Λ` Collar -/

section StageOuterCollarUpgrade

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma fplus_euc2_abs_le (v : Euc 2) (i : Fin 2) : |v i| ≤ ‖v‖ :=
  Real.norm_eq_abs (v i) ▸ PiLp.norm_apply_le v i

private lemma fplus_normalSign_norm {sgn : ℝ} (hsgn : |sgn| = 1) (w : ℂ) :
    ‖p1bStep3_normalSign sgn w‖ = ‖w‖ := by
  have hs2 : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn]; norm_num
  have hsq : ‖p1bStep3_normalSign sgn w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [p1bStep3_normalSign]
    linear_combination (w.im * w.im) * hs2
  nlinarith [norm_nonneg (p1bStep3_normalSign sgn w), norm_nonneg w]

private lemma fplus_extPolar_norm_bounds {η δ ρ Λ sgn : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 16)
    (hρ0 : 0 < ρ) (hρ_η : ρ < η / 32) (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) (hsgn : |sgn| = 1)
    {z : Euc4} (hu_lo : 1 - 2 * δ ≤ ‖(euc4ToEuc2Prod z).1‖) (hu_hi : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + δ / 4)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 5 / 4) :
    let q := p1bStep3A_extPolarCollarMap η δ ρ Λ sgn z
    |‖q.1‖ - 1| ≤ 2 * δ + 2 * ρ ∧ ‖q.2‖ ≤ 3 * ρ ∧
    (‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖q.1‖ < 1 ∧ 1 - η / 4 < ‖q.1‖) := by
  intro q
  set u := (euc4ToEuc2Prod z).1
  set v := (euc4ToEuc2Prod z).2
  have hδ8 : δ ≤ 1 / 8 := by linarith
  have hρ16 : ρ ≤ 1 / 16 := by linarith
  have hv0 : |v 0| ≤ 5 / 4 := (fplus_euc2_abs_le v 0).trans hv
  have hv1 : |v 1| ≤ 5 / 4 := (fplus_euc2_abs_le v 1).trans hv
  have hcos_ge : 7 / 8 ≤ Real.cos (v 1 / 8) := fplus_cos_eighth_ge (by linarith)
  have houter : q = (((p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u‖ (v 1)).1 / ‖u‖) • euc2ToComplex_A9 u,
      ⟨(ρ / 8) * v 0, (p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u‖ (v 1)).2⟩) := by
    dsimp only [q]
    by_cases hle : ‖u‖ ≤ 1 - δ / 2
    · rw [p1bStep3A_extPolarCollarMap_eq_polar hle, p1bStep3_polarCollarMap_eq_outer (by linarith)]
      have hchi1 : p1bStep3_collarChi η ‖u‖ = 1 := p1bStep3_collarChi_one hη0 (by linarith)
      have hchi2 : p1bStep3A_extChi δ ‖u‖ = 0 := p1bStep3A_extChi_zero hδ0 hle
      have hrn : p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u‖ (v 1) = p1bStep3_radNorm2D η ρ sgn ‖u‖ (v 1) := by
        unfold p1bStep3A_extRadNorm2D p1bStep3A_extAmp p1bStep3_radNorm2D
        rw [hchi1, hchi2]; simp
      rw [hrn]
    · unfold p1bStep3A_extPolarCollarMap; exact ite_eq_right hle
  have hc := p1bStep3A_extChi_mem_Icc δ ‖u‖
  have hamp_lo : 1 / 2 ≤ p1bStep3A_extAmp δ Λ ‖u‖ :=
    p1bStep3A_extRadNorm2D_amp_pos hΛ0 hΛ2 (by linarith)
  have hamp_hi : p1bStep3A_extAmp δ Λ ‖u‖ ≤ 2 := by
    unfold p1bStep3A_extAmp
    have hχΛ : p1bStep3A_extChi δ ‖u‖ * Λ ≤ 1 / 2 := by nlinarith [hc.1, hc.2, hΛ0, hΛ2]
    have hnn : 0 ≤ p1bStep3A_extChi δ ‖u‖ * Λ := mul_nonneg hc.1 hΛ0.le
    nlinarith [hχΛ, hnn, hu_lo, hu_hi, hδ8]
  have hbase_lo : 1 - 2 * δ ≤ (1 - p1bStep3A_extChi δ ‖u‖) * ‖u‖ + p1bStep3A_extChi δ ‖u‖ := by
    nlinarith [hc.1, hc.2, hu_lo, hδ8]
  have hbase_hi : (1 - p1bStep3A_extChi δ ‖u‖) * ‖u‖ + p1bStep3A_extChi δ ‖u‖ ≤ 1 + δ / 4 := by
    nlinarith [hc.1, hc.2, hu_hi, hδ8]
  have hterm_pos : 0 < ρ * p1bStep3A_extAmp δ Λ ‖u‖ * Real.cos (v 1 / 8) := by
    have : 0 < Real.cos (v 1 / 8) := by linarith
    positivity
  have hterm_le : ρ * p1bStep3A_extAmp δ Λ ‖u‖ * Real.cos (v 1 / 8) ≤ 2 * ρ := by
    have h1 : ρ * p1bStep3A_extAmp δ Λ ‖u‖ ≤ 2 * ρ := by nlinarith [hρ0, hamp_hi]
    exact (mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)).trans h1
  have hrn1_pos : 0 < (p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u‖ (v 1)).1 := by
    change 0 < (1 - p1bStep3A_extChi δ ‖u‖) * ‖u‖ + p1bStep3A_extChi δ ‖u‖ -
      ρ * p1bStep3A_extAmp δ Λ ‖u‖ * Real.cos (v 1 / 8)
    linarith only [hbase_lo, hterm_le, hδ_η, hρ_η, hη1]
  have hq1_norm : ‖q.1‖ = (p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u‖ (v 1)).1 := by
    rw [houter]; dsimp only
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hrn1_pos.le (norm_nonneg _)),
      LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith [hδ8] : ‖u‖ ≠ 0)]
  refine ⟨?_, ?_, fun hu1 => ?_⟩
  · rw [hq1_norm, abs_le]
    change -(2 * δ + 2 * ρ) ≤ (1 - p1bStep3A_extChi δ ‖u‖) * ‖u‖ + p1bStep3A_extChi δ ‖u‖ -
      ρ * p1bStep3A_extAmp δ Λ ‖u‖ * Real.cos (v 1 / 8) - 1 ∧
      (1 - p1bStep3A_extChi δ ‖u‖) * ‖u‖ + p1bStep3A_extChi δ ‖u‖ -
      ρ * p1bStep3A_extAmp δ Λ ‖u‖ * Real.cos (v 1 / 8) - 1 ≤ 2 * δ + 2 * ρ
    exact ⟨by linarith only [hbase_lo, hterm_le], by linarith only [hbase_hi, hterm_pos, hδ0, hρ0]⟩
  · have hre : |q.2.re| ≤ ρ := by
      rw [houter]; change |(ρ / 8) * v 0| ≤ ρ
      rw [abs_mul, abs_of_pos (by positivity : 0 < ρ / 8)]; nlinarith [hv0, hρ0]
    have him : |q.2.im| ≤ 2 * ρ := by
      rw [houter]; change |sgn * (ρ * p1bStep3A_extAmp δ Λ ‖u‖ * Real.sin (v 1 / 8))| ≤ 2 * ρ
      rw [abs_mul, hsgn, one_mul, abs_mul, abs_of_pos (by positivity : 0 < ρ * p1bStep3A_extAmp δ Λ ‖u‖)]
      have h1 : ρ * p1bStep3A_extAmp δ Λ ‖u‖ * |Real.sin (v 1 / 8)| ≤ ρ * p1bStep3A_extAmp δ Λ ‖u‖ * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      nlinarith only [h1, hamp_hi, hρ0]
    have hsq : ‖q.2‖ ^ 2 ≤ (3 * ρ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hr2 : q.2.re ^ 2 ≤ ρ ^ 2 := by rw [← sq_abs]; nlinarith only [abs_nonneg q.2.re, hre, hρ0]
      have hi2 : q.2.im ^ 2 ≤ (2 * ρ) ^ 2 := by rw [← sq_abs]; nlinarith only [abs_nonneg q.2.im, him, hρ0]
      nlinarith only [hr2, hi2, hρ0]
    nlinarith only [hsq, norm_nonneg q.2, hρ0]
  · rw [hq1_norm]
    have hbase1 : (1 - p1bStep3A_extChi δ ‖u‖) * ‖u‖ + p1bStep3A_extChi δ ‖u‖ ≤ 1 := by
      nlinarith only [hc.1, hc.2, hu1]
    change (1 - p1bStep3A_extChi δ ‖u‖) * ‖u‖ + p1bStep3A_extChi δ ‖u‖ -
      ρ * p1bStep3A_extAmp δ Λ ‖u‖ * Real.cos (v 1 / 8) < 1 ∧
      1 - η / 4 < (1 - p1bStep3A_extChi δ ‖u‖) * ‖u‖ + p1bStep3A_extChi δ ‖u‖ -
      ρ * p1bStep3A_extAmp δ Λ ‖u‖ * Real.cos (v 1 / 8)
    exact ⟨by linarith only [hbase1, hterm_pos], by linarith only [hη0, hδ_η, hρ_η, hbase_lo, hterm_le]⟩

private lemma fplus_polarCollarMap_re (η ρ sgn : ℝ) (z : Euc4) :
    (p1bStep3_polarCollarMap η ρ sgn z).2.re = (ρ / 8) * (euc4ToEuc2Prod z).2 0 := by
  by_cases hle : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2
  · rw [p1bStep3_polarCollarMap_eq_inner hle]
  · rw [p1bStep3_polarCollarMap_eq_outer (lt_of_not_ge hle)]

private lemma fplus_extPolarCollarMap_re (η δ ρ Λ sgn : ℝ) (z : Euc4) :
    (p1bStep3A_extPolarCollarMap η δ ρ Λ sgn z).2.re = (ρ / 8) * (euc4ToEuc2Prod z).2 0 := by
  by_cases hle : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ / 2
  · rw [p1bStep3A_extPolarCollarMap_eq_polar hle]; exact fplus_polarCollarMap_re η ρ sgn z
  · unfold p1bStep3A_extPolarCollarMap; rw [ite_eq_right hle]

private lemma fplus_polarCollarMap_im_eq_zero_iff {η ρ sgn : ℝ}
    (hρ0 : 0 < ρ) (hsgn : |sgn| = 1) {z : Euc4} (hv1 : |(euc4ToEuc2Prod z).2 1| ≤ 3 / 2) :
    (p1bStep3_polarCollarMap η ρ sgn z).2.im = 0 ↔ (euc4ToEuc2Prod z).2 1 = 0 := by
  have hsgn_ne : sgn ≠ 0 := by intro h; rw [h, abs_zero] at hsgn; norm_num at hsgn
  set u := (euc4ToEuc2Prod z).1
  set v := (euc4ToEuc2Prod z).2
  by_cases hle : ‖u‖ ≤ 1 - η / 2
  · rw [p1bStep3_polarCollarMap_eq_inner hle]
    change sgn * ((ρ / 8) * v 1) = 0 ↔ v 1 = 0
    constructor
    · intro h0; exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hsgn_ne)).resolve_left (by positivity)
    · intro h0; rw [h0]; ring
  · rw [p1bStep3_polarCollarMap_eq_outer (lt_of_not_ge hle)]
    change sgn * ((1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1 +
      p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8)) = 0 ↔ v 1 = 0
    have hc := p1bStep3_collarChi_mem_Icc η ‖u‖
    constructor
    · intro h0
      have hsum : (1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1 +
          p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8) = 0 :=
        (mul_eq_zero.mp h0).resolve_left hsgn_ne
      rcases lt_trichotomy (v 1) 0 with hneg | hzero | hpos
      · exfalso
        have hv_lt : -v 1 / 8 < Real.pi := by
          have : -v 1 ≤ 3 / 2 := by linarith [(abs_le.mp hv1).1]
          linarith [Real.pi_gt_three]
        have hsin_neg : Real.sin (v 1 / 8) < 0 := by
          have h1 : 0 < Real.sin (-v 1 / 8) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hv_lt
          have h2 : -v 1 / 8 = -(v 1 / 8) := by ring
          rw [h2, Real.sin_neg] at h1; linarith
        have ha : (1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1 ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith [hc.2]) (by positivity)) hneg.le
        have hb : p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc.1 hρ0.le) hsin_neg.le
        by_cases hχ : p1bStep3_collarChi η ‖u‖ = 0
        · rw [hχ] at hsum; nlinarith [hρ0, hneg]
        · have hχp : 0 < p1bStep3_collarChi η ‖u‖ := lt_of_le_of_ne hc.1 (Ne.symm hχ)
          have hb' : p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8) < 0 :=
            mul_neg_of_pos_of_neg (mul_pos hχp hρ0) hsin_neg
          linarith
      · exact hzero
      · exfalso
        have hv_lt : v 1 / 8 < Real.pi := by
          have : v 1 ≤ 3 / 2 := (abs_le.mp hv1).2
          linarith [Real.pi_gt_three]
        have hsin_pos : 0 < Real.sin (v 1 / 8) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hv_lt
        have ha : 0 ≤ (1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1 :=
          mul_nonneg (mul_nonneg (by linarith [hc.2]) (by positivity)) hpos.le
        have hb : 0 ≤ p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8) :=
          mul_nonneg (mul_nonneg hc.1 hρ0.le) hsin_pos.le
        by_cases hχ : p1bStep3_collarChi η ‖u‖ = 0
        · rw [hχ] at hsum; nlinarith [hρ0, hpos]
        · have hχp : 0 < p1bStep3_collarChi η ‖u‖ := lt_of_le_of_ne hc.1 (Ne.symm hχ)
          have hb' : 0 < p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8) :=
            mul_pos (mul_pos hχp hρ0) hsin_pos
          linarith
    · intro h0; rw [h0]; simp

private lemma fplus_polarCollarMap_handle_mem_pd {η ρ sgn : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (hρ0 : 0 < ρ) (hρ_η : ρ < η / 32) (hsgn : |sgn| = 1)
    {r : FramedSurface} (hη_sites : ∀ p ∈ r.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    {z : Euc4} (hu1 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1) (hv1 : ‖(euc4ToEuc2Prod z).2‖ ≤ 1)
    (hAvoid : ∀ p ∈ r.sites.sites, p.radius ≤ ‖euc2ToComplex_A9 (euc4ToEuc2Prod z).1 - p.center‖) :
    let q := p1bStep3_polarCollarMap η ρ sgn z
    q.1 ∈ r.sites.puncturedDisk ∧ ‖q.2‖ ≤ 2 * ρ := by
  intro q
  set u := (euc4ToEuc2Prod z).1
  set v := (euc4ToEuc2Prod z).2
  have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv1
  have hvv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv1
  by_cases hle : ‖u‖ ≤ 1 - η / 2
  · have hq : q = (euc2ToComplex_A9 u, ⟨(ρ / 8) * v 0, sgn * ((ρ / 8) * v 1)⟩) :=
      p1bStep3_polarCollarMap_eq_inner hle
    rw [hq]
    refine ⟨⟨mem_closedUnitDisk_iff.mpr (by rw [LinearIsometryEquiv.norm_map]; exact hu1), ?_⟩, ?_⟩
    · intro hmem
      rcases Set.mem_iUnion₂.mp hmem with ⟨p, hp, hlt⟩
      rw [ScaledDisk.mem_image_iff, mem_ball_zero_iff] at hlt
      have hinv : p.inverse.parametrize (euc2ToComplex_A9 u) = (p.radius⁻¹ : ℝ) • (euc2ToComplex_A9 u - p.center) := by
        change (-p.radius⁻¹) • p.center + p.radius⁻¹ • euc2ToComplex_A9 u = _; rw [neg_smul, smul_sub]; abel
      rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le)] at hlt
      have h1 := mul_lt_mul_of_pos_left hlt p.radius_pos
      rw [← mul_assoc, mul_inv_cancel₀ p.radius_pos.ne', one_mul, mul_one] at h1
      linarith [hAvoid p hp]
    · have hsq : ‖(⟨(ρ / 8) * v 0, sgn * ((ρ / 8) * v 1)⟩ : ℂ)‖ ^ 2 ≤ (2 * ρ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hs2 : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn]; norm_num
        have h1 : ((ρ / 8) * v 0) ^ 2 ≤ (ρ / 8) ^ 2 := by
          have : v 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (v 0), hv0]
          nlinarith [sq_nonneg (ρ / 8)]
        have h2 : (sgn * ((ρ / 8) * v 1)) ^ 2 ≤ (ρ / 8) ^ 2 := by
          have : v 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (v 1), hvv1]
          have : (sgn * ((ρ / 8) * v 1)) ^ 2 = sgn ^ 2 * ((ρ / 8) ^ 2 * v 1 ^ 2) := by ring
          rw [this, hs2, one_mul]; nlinarith [sq_nonneg (ρ / 8)]
        nlinarith [hρ0]
      nlinarith [norm_nonneg (⟨(ρ / 8) * v 0, sgn * ((ρ / 8) * v 1)⟩ : ℂ), hρ0]
  · have hgt : 1 - η / 2 < ‖u‖ := lt_of_not_ge hle
    have hq : q = (((p1bStep3_radNorm2D η ρ sgn ‖u‖ (v 1)).1 / ‖u‖) • euc2ToComplex_A9 u,
        ⟨(ρ / 8) * v 0, (p1bStep3_radNorm2D η ρ sgn ‖u‖ (v 1)).2⟩) :=
      p1bStep3_polarCollarMap_eq_outer hgt
    have hc := p1bStep3_collarChi_mem_Icc η ‖u‖
    have hcos_ge : 7 / 8 ≤ Real.cos (v 1 / 8) := fplus_cos_eighth_ge (by linarith)
    have hterm_nn : 0 ≤ ρ * p1bStep3_collarChi η ‖u‖ * Real.cos (v 1 / 8) :=
      mul_nonneg (mul_nonneg hρ0.le hc.1) (by linarith)
    have hterm_le : ρ * p1bStep3_collarChi η ‖u‖ * Real.cos (v 1 / 8) ≤ ρ := by
      have h1 : ρ * p1bStep3_collarChi η ‖u‖ ≤ ρ := by nlinarith [hρ0, hc.2]
      exact (mul_le_of_le_one_right (mul_nonneg hρ0.le hc.1) (Real.cos_le_one _)).trans h1
    have hrn1_pos : 0 < (p1bStep3_radNorm2D η ρ sgn ‖u‖ (v 1)).1 := by
      change 0 < ‖u‖ - ρ * p1bStep3_collarChi η ‖u‖ * Real.cos (v 1 / 8); linarith
    have hq1_norm : ‖q.1‖ = (p1bStep3_radNorm2D η ρ sgn ‖u‖ (v 1)).1 := by
      rw [hq]; dsimp only
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hrn1_pos.le (norm_nonneg _)),
        LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith : ‖u‖ ≠ 0)]
    have hq1_le : ‖q.1‖ ≤ 1 := by
      rw [hq1_norm]; change ‖u‖ - ρ * p1bStep3_collarChi η ‖u‖ * Real.cos (v 1 / 8) ≤ 1; linarith
    have hq1_gt : 1 - η < ‖q.1‖ := by
      rw [hq1_norm]; change 1 - η < ‖u‖ - ρ * p1bStep3_collarChi η ‖u‖ * Real.cos (v 1 / 8); linarith
    refine ⟨⟨mem_closedUnitDisk_iff.mpr hq1_le, ?_⟩, ?_⟩
    · intro hmem
      rcases Set.mem_iUnion₂.mp hmem with ⟨p, hp, hlt⟩
      rw [ScaledDisk.mem_image_iff, mem_ball_zero_iff] at hlt
      have hinv : p.inverse.parametrize q.1 = (p.radius⁻¹ : ℝ) • (q.1 - p.center) := by
        change (-p.radius⁻¹) • p.center + p.radius⁻¹ • q.1 = _; rw [neg_smul, smul_sub]; abel
      rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le)] at hlt
      have h1 := mul_lt_mul_of_pos_left hlt p.radius_pos
      rw [← mul_assoc, mul_inv_cancel₀ p.radius_pos.ne', one_mul, mul_one] at h1
      have htri : ‖q.1‖ ≤ ‖p.center‖ + ‖q.1 - p.center‖ := by
        calc ‖q.1‖ = ‖p.center + (q.1 - p.center)‖ := by ring_nf
          _ ≤ ‖p.center‖ + ‖q.1 - p.center‖ := norm_add_le _ _
      linarith [hη_sites p hp, p.radius_pos, hq1_gt, htri, h1]
    · have hre : |q.2.re| ≤ ρ / 8 := by
        rw [hq]; change |(ρ / 8) * v 0| ≤ ρ / 8
        rw [abs_mul, abs_of_pos (by positivity : 0 < ρ / 8)]; nlinarith [hv0, hρ0]
      have him : |q.2.im| ≤ ρ := by
        rw [hq]
        change |sgn * ((1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1 +
          p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8))| ≤ ρ
        rw [abs_mul, hsgn, one_mul]
        calc |(1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1 + p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8)|
            ≤ |(1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1| + |p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8)| :=
              abs_add_le _ _
          _ = (1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * |v 1| +
              p1bStep3_collarChi η ‖u‖ * ρ * |Real.sin (v 1 / 8)| := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul,
                abs_of_nonneg (sub_nonneg.mpr hc.2), abs_of_pos (by positivity : 0 < ρ / 8),
                abs_of_nonneg hc.1, abs_of_pos hρ0]
          _ ≤ (1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * 1 + p1bStep3_collarChi η ‖u‖ * ρ * 1 := by
              have h1 : (1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * |v 1| ≤
                  (1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * 1 :=
                mul_le_mul_of_nonneg_left hvv1 (mul_nonneg (sub_nonneg.mpr hc.2) (by positivity : (0 : ℝ) ≤ ρ / 8))
              have h2 : p1bStep3_collarChi η ‖u‖ * ρ * |Real.sin (v 1 / 8)| ≤
                  p1bStep3_collarChi η ‖u‖ * ρ * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (mul_nonneg hc.1 hρ0.le)
              linarith only [h1, h2]
          _ ≤ ρ := by nlinarith [hc.1, hc.2, hρ0]
      have hsq : ‖q.2‖ ^ 2 ≤ (2 * ρ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hr2 : q.2.re ^ 2 ≤ (ρ / 8) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg q.2.re, hre, hρ0]
        have hi2 : q.2.im ^ 2 ≤ ρ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg q.2.im, him, hρ0]
        nlinarith [hρ0]
      nlinarith [norm_nonneg q.2, hρ0]

set_option maxHeartbeats 3200000 in
/-- **Zero-Im Outer-Collar Upgrade (`fplus_oaiStage_upgrade_extCollar`)**:
Produces `(ρ_ext, ρ_tube)` (independent of `S_ch` and `η_col`!) such that for ANY `ρ_tor ∈ (0, ρ_ext)`
and ANY `S_ch : SmoothModelSurfaceStage4D b_ch` from `p1bStep3_oaiStage_to_smoothModelSurface`,
upgrades `S_ch` via `SmoothModelSurfaceStage4D.replaceOuterBase` to `S_ext : SmoothModelSurfaceStage4D b_ch`
(SAME `b_ch`, IDENTICAL `basisA`, `basisB`, `torusMap`!) agreeing with
`S_par.torusMap j_par ∘ extBasisModel4D side ∘ collarLinMap Λ` on `1 - δ_col / 4 ≤ ‖p.1‖ ≤ 1`,
staying inside `Φ '' (r_ch.chart '' (r_ch.sites.surface ×ˢ closedBall 0 (4 * ρ_tor)))`,
and enjoying full `w.im = 0 ↔ v₁ = 0` nonzero-shift avoidance (both of the entire `w.im = 0` slice
in the `ρ_tube`-tube and of `Φ '' r_ch.image` for both `S_ext.subStage` and `S_ext.rotNegPiDivTwo.subStage`)! -/
theorem fplus_oaiStage_upgrade_extCollar
    {K : Set M}
    (r_par r_ch : FramedSurface)
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hrch_W : r_ch.image ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (p_j : r_par.sites.sites) (side : Bool)
    (hgerm : SameBoundaryGerm r_ch.attachingBoundary.chart
      (r_par.chart ∘ r_par.sites.outletChart p_j.1 (if side then .second else .first) 1))
    {η Λ sgn_par : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ r_ch.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) (hsgn_par : |sgn_par| = 1) :
    ∃ (ρ_ext ρ_tube : ℝ), 0 < ρ_ext ∧ 0 < ρ_tube ∧ 4 * ρ_ext < ρ_tube ∧
      ρ_ext ≤ η / 32 ∧ ρ_ext ≤ 1 / (16 * Real.pi) ∧
      ∀ (ρ_tor : ℝ), 0 < ρ_tor → ρ_tor < ρ_ext →
        let lam := 2 * Real.pi * ρ_tor
        let sgn_ch : ℝ := if side then -sgn_par else sgn_par
        let TW : Euc4 → Euc4 := p1bStep3_collarTwistEuc4 η (p1bStep3_pinchBridgeLift lam)
        ∀ {b_ch : FramedDiskBoundary M K} (S_ch : SmoothModelSurfaceStage4D b_ch)
          {η_col : ℝ} (_hηcol0 : 0 < η_col) (_hηcol_le : η_col ≤ η / 2)
          (_hSch_col : ∀ p : StandardHandle, 1 - η_col ≤ ‖(p.1 : Euc2)‖ →
            S_ch.baseMap (handleToEuc4 p) =
              Φ (r_ch.attachingBoundary.chart (p1bStep3_polarCollarMap η ρ_tor sgn_ch (TW (handleToEuc4 p)))))
          (_hSch_base : ∀ p : StandardHandle, p ∈ puncturedDiscBase S_ch.toThickened.genus S_ch.genus_pos →
            ∃ u' : ClosedD2,
              (∀ q ∈ r_ch.sites.sites, q.radius ≤ ‖euc2ToComplex_A9 u'.1 - q.center‖) ∧
              S_ch.baseMap (handleToEuc4 p) =
                Φ (r_ch.chart (r_ch.sites.thickenedBase
                  (p1bStep3_polarCollarMap η ρ_tor sgn_ch (TW (handleToEuc4 (u', p.2)))))))
          (e_ch : Fin S_ch.toThickened.genus ≃ r_ch.sites.sites)
          (_hSch_tor : ∀ (j : Fin S_ch.toThickened.genus) (z : Euc4),
            S_ch.torusMap j z =
              Φ (r_ch.chart (Prod.map (r_ch.sites.torusInclusion (e_ch j).1) id
                (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * (ρ_tor / 8)) (ρ_tor / 8) sgn_ch z)))),
        ∃ (δ_col : ℝ) (S_ext : SmoothModelSurfaceStage4D b_ch) (hG : S_ext.toThickened.genus = S_ch.toThickened.genus),
          0 < δ_col ∧ δ_col ≤ η / 16 ∧ δ_col ≤ 1 / 16 ∧
          (∀ j : Fin S_ch.toThickened.genus,
            S_ext.toThickened.basisA (j.cast hG.symm) = S_ch.toThickened.basisA j ∧
            S_ext.toThickened.basisB (j.cast hG.symm) = S_ch.toThickened.basisB j ∧
            S_ext.torusMap (j.cast hG.symm) = S_ch.torusMap j) ∧
          S_ext.toThickened.thickening ⊆ Φ '' W ∧
          S_ext.toThickened.thickening ⊆
            Φ '' (r_ch.chart '' (r_ch.sites.surface ×ˢ closedBall (0 : ℂ) (4 * ρ_tor))) ∧
          (∀ p : StandardHandle, 1 - δ_col / 4 ≤ ‖(p.1 : Euc2)‖ →
            S_ext.baseMap (handleToEuc4 p) =
              Φ (r_par.chart (Prod.map (r_par.sites.torusInclusion p_j.1) id
                (p1bStep3_oaiTorusPinchedMapSigned lam ρ_tor sgn_par
                  (extBasisModel4D side (collarLinMap Λ (handleToEuc4 p))))))) ∧
          (∀ p : StandardHandle, 1 - δ_col / 4 ≤ ‖(p.1 : Euc2)‖ →
            S_ext.baseMap (euc2ProdToEuc4 (p.1.1, 0)) ∈ Φ '' r_ch.image) ∧
          (∀ {α ρ_s : ℝ} (_hα0 : α ≠ 0) (hα200 : |α| ≤ 1 / 200)
            (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin α| / 8),
            let hρs32 : ρ_s ≤ 1 / 32 := by
              have : |Real.sin α| ≤ 1 / 200 := Real.abs_sin_le_abs.trans hα200; linarith
            Disjoint (S_ext.subStage hα200 hρs0 hρs32).toThickened.thickening
              (Φ '' (r_ch.chart '' {x : r_ch.sites.ambientSurface × ℂ |
                x.1 ∈ r_ch.sites.surface ∧ ‖x.2‖ < ρ_tube ∧ x.2.im = 0})) ∧
            Disjoint (S_ext.subStage hα200 hρs0 hρs32).toThickened.thickening (Φ '' r_ch.image) ∧
            Disjoint (S_ext.rotNegPiDivTwo.subStage hα200 hρs0 hρs32).toThickened.thickening (Φ '' r_ch.image)) := by
  classical
  obtain ⟨C_η, hC_pos, hC_bd⟩ := p1bStep3_collarChi_deriv_bound hη0
  obtain ⟨e_r, U_surf, _, _, ρ_tube, _, _, he_eq, _, hU_sub, hρtube_pos, htube_sub,
    _, _, _, _, _, _, _, _⟩ := p1bStep3_oai_stage_openTube r_ch hWo hrch_W
  obtain ⟨V_g, hVg_nhds, hVg_eq⟩ := Filter.eventually_iff_exists_mem.mp hgerm
  obtain ⟨V_g', hVg'_o, hatt_Vg', hVg'_sub⟩ := _root_.mem_nhdsSet_iff_exists.mp hVg_nhds
  obtain ⟨H_att, hHatt_o, hatt_H, hHatt_dif⟩ := r_ch.attachingBoundary.diffeoOn.extends_to_open isCompact_attachingCircle
  have hVatt_o : IsOpen (V_g' ∩ (H_att ∩ r_ch.attachingBoundary.chart ⁻¹' W)) :=
    hVg'_o.inter (hHatt_dif.cont.isOpen_inter_preimage hHatt_o hWo)
  have hatt_Vatt : attachingCircle ⊆ V_g' ∩ (H_att ∩ r_ch.attachingBoundary.chart ⁻¹' W) := fun x hx =>
    ⟨hatt_Vg' hx, hatt_H hx, hrch_W (r_ch.attachingBoundary_subset_image ⟨x, hx, rfl⟩)⟩
  obtain ⟨ε_g, hεg0, hεg_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hVatt_o hatt_Vatt
  let ρ_ext : ℝ := min (η / 32) (min (1 / (16 * Real.pi)) (min (1 / (4 * C_η)) (min (ε_g / 8) (ρ_tube / 8))))
  have hρext_pos : 0 < ρ_ext := by
    dsimp [ρ_ext]
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hρext_tube : ρ_ext ≤ ρ_tube / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨ρ_ext, ρ_tube, hρext_pos, hρtube_pos, by linarith,
    min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  intro ρ_tor hρ0 hρ_lt lam sgn_ch TW b_ch S_ch η_col hηcol0 hηcol_le hSch_col hSch_base e_ch hSch_tor
  have hρ_η : ρ_tor < η / 32 := lt_of_lt_of_le hρ_lt (min_le_left _ _)
  have hρ_pi : ρ_tor ≤ 1 / (16 * Real.pi) := le_of_lt (lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans (min_le_left _ _)))
  have hρC : ρ_tor * C_η ≤ 1 / 4 := by
    have h1 : ρ_tor ≤ 1 / (4 * C_η) :=
      le_of_lt (lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have h2 : (1 / (4 * C_η)) * C_η = 1 / 4 := by field_simp [hC_pos.ne']
    nlinarith [h1, hC_pos]
  have hρ_εg : ρ_tor < ε_g / 8 :=
    lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hρ_tube : ρ_tor < ρ_tube / 8 := lt_of_lt_of_le hρ_lt hρext_tube
  have hsgn_ch : |sgn_ch| = 1 := by dsimp [sgn_ch]; split_ifs <;> simp [hsgn_par]
  have hsgn_ch_ne : sgn_ch ≠ 0 := by intro h; rw [h, abs_zero] at hsgn_ch; norm_num at hsgn_ch
  have hlam0 : 0 < lam := by dsimp [lam]; positivity
  have hlam1 : lam ≤ 1 := by
    dsimp [lam]
    have h1 : 2 * Real.pi * ρ_tor ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hρ_pi (by positivity)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  have hlam8_0 : 0 < 2 * Real.pi * (ρ_tor / 8) := by positivity
  have hlam8_1 : 2 * Real.pi * (ρ_tor / 8) ≤ 1 := by linarith
  obtain ⟨hH_cd, hH_pos, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
  obtain ⟨hTW_cd, hTW_bij, hTW_inj, hTW_norm, hTW_snd, hTW_id⟩ :=
    p1bStep3_collarTwistEuc4_props hη0 (by linarith) hH_cd hH_pos hH_per
  let δ_s : ℝ := min (η_col / 2) (min (η / 16) (ε_g / 8))
  have hδs0 : 0 < δ_s := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδs_col : δ_s ≤ η_col / 2 := min_le_left _ _
  have hδs_η : δ_s ≤ η / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hδs_εg : δ_s ≤ ε_g / 8 := (min_le_right _ _).trans (min_le_right _ _)
  let δ_col : ℝ := δ_s / 2
  have hδc0 : 0 < δ_col := by dsimp [δ_col]; positivity
  have hδc_η16 : δ_col ≤ η / 16 := by dsimp [δ_col]; linarith
  have hδc_η : δ_col ≤ η / 8 := by dsimp [δ_col]; linarith
  have hδc16 : δ_col ≤ 1 / 16 := by dsimp [δ_col]; linarith
  obtain ⟨hUext_o, hext_cd, hext_bij, hext_inj⟩ :=
    fplus_extPolarCollarMap_props_anyDelta hη0 hη1 hδc0 hδc_η hρ0 hρ_η hΛ0 hΛ2 hsgn_ch hC_pos hC_bd hρC
  obtain ⟨hsc_cd, hsc_bij⟩ := fplus_scaleV_contDiff_bij hδs0 (by linarith)
  -- Helper: any `q = extPolar (TW (scaleV z))` for `1 - δ_s ≤ ‖u‖ ≤ 1 + δ_col/4, ‖v‖ ≤ 5/4` lands in `V_g' ∩ H_att ∩ chart⁻¹ W`!
  have hq_in_Vatt : ∀ z : Euc4, 1 - δ_s ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + δ_col / 4 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 5 / 4 →
      let q := p1bStep3A_extPolarCollarMap η δ_col ρ_tor Λ sgn_ch (TW (fplus_scaleV δ_s z))
      q ∈ V_g' ∩ (H_att ∩ r_ch.attachingBoundary.chart ⁻¹' W) ∧
      |‖q.1‖ - 1| ≤ 2 * δ_col + 2 * ρ_tor ∧ ‖q.2‖ ≤ 3 * ρ_tor ∧
      (‖(euc4ToEuc2Prod z).1‖ ≤ 1 → q.1 ∈ r_ch.sites.puncturedDisk ∧ 1 - η / 4 < ‖q.1‖) := by
    intro z hu_lo hu_hi hv q
    have hnorm_tw : ‖(euc4ToEuc2Prod (TW (fplus_scaleV δ_s z))).1‖ = ‖(euc4ToEuc2Prod z).1‖ := by
      rw [hTW_norm, fplus_scaleV_fst]
    have hv_tw : ‖(euc4ToEuc2Prod (TW (fplus_scaleV δ_s z))).2‖ ≤ 5 / 4 := by
      rw [hTW_snd, fplus_scaleV_snd, norm_smul,
        Real.norm_of_nonneg (by linarith [(fplus_scaleSigma_bounds δ_s ‖(euc4ToEuc2Prod z).1‖).1])]
      nlinarith [(fplus_scaleSigma_bounds δ_s ‖(euc4ToEuc2Prod z).1‖).2, hv, norm_nonneg (euc4ToEuc2Prod z).2]
    obtain ⟨h1, h2, h3⟩ := fplus_extPolar_norm_bounds hη0 hη1 hδc0 hδc_η16 hρ0 hρ_η hΛ0 hΛ2 hsgn_ch
      (by rw [hnorm_tw]; dsimp [δ_col]; linarith) (by rw [hnorm_tw]; exact hu_hi) hv_tw
    have hq_th : q ∈ Metric.thickening ε_g attachingCircle := by
      refine Metric.mem_thickening_iff.mpr ⟨((radialDirection q.1).val, 0),
        attachingCircle_iff.mpr ⟨unitSphere.unit _, rfl⟩, ?_⟩
      have hdist1 : dist q.1 (radialDirection q.1).val = |‖q.1‖ - 1| := by
        rw [dist_eq_norm]
        have hsub : q.1 - (radialDirection q.1).val = (‖q.1‖ - 1) • (radialDirection q.1).val := by
          rw [sub_smul, one_smul, scale_radialDirection]
        rw [hsub, norm_smul, Real.norm_eq_abs, unitSphere.unit _, mul_one]
      rw [Prod.dist_eq, hdist1, dist_zero_right]
      exact max_lt (by dsimp [δ_col] at h1; linarith [h1, hδs_εg, hρ_εg]) (by linarith [h2, hρ_εg])
    refine ⟨hεg_thick hq_th, h1, h2, fun hu1 => ?_⟩
    obtain ⟨hq_lt1, hq_gt⟩ := h3 (by rw [hnorm_tw]; exact hu1)
    refine ⟨⟨mem_closedUnitDisk_iff.mpr hq_lt1.le, ?_⟩, hq_gt⟩
    intro hmem
    rcases Set.mem_iUnion₂.mp hmem with ⟨p, hp, hlt⟩
    rw [ScaledDisk.mem_image_iff, mem_ball_zero_iff] at hlt
    have hdist : ‖q.1 - p.center‖ < p.radius := by
      have hinv : p.inverse.parametrize q.1 = (p.radius⁻¹ : ℝ) • (q.1 - p.center) := by
        change (-p.radius⁻¹) • p.center + p.radius⁻¹ • q.1 = _; rw [neg_smul, smul_sub]; abel
      rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le)] at hlt
      have := mul_lt_mul_of_pos_left hlt p.radius_pos
      rwa [← mul_assoc, mul_inv_cancel₀ p.radius_pos.ne', one_mul, mul_one] at this
    have htri : ‖q.1‖ ≤ ‖p.center‖ + ‖q.1 - p.center‖ := by
      calc ‖q.1‖ = ‖p.center + (q.1 - p.center)‖ := by ring_nf
        _ ≤ ‖p.center‖ + ‖q.1 - p.center‖ := norm_add_le _ _
    linarith [hη_sites p hp, p.radius_pos, hq_gt, htri, hdist]
  -- Helper: scaling a `StandardHandle` by `fplus_scaleV δ_s` stays in `StandardHandle` and preserves `puncturedDiscBase`.
  let scaleHandle : StandardHandle → StandardHandle := fun p =>
    (p.1, ⟨fplus_scaleSigma δ_s ‖(p.1 : Euc2)‖ • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [(fplus_scaleSigma_bounds δ_s ‖(p.1 : Euc2)‖).1])]
      nlinarith [(fplus_scaleSigma_bounds δ_s ‖(p.1 : Euc2)‖).2, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1])⟩)
  have hscaleHandle_eq : ∀ p : StandardHandle, fplus_scaleV δ_s (handleToEuc4 p) = handleToEuc4 (scaleHandle p) := by
    intro p; simp [fplus_scaleV, handleToEuc4, scaleHandle]
  have hscaleHandle_mem : ∀ {p : StandardHandle},
      p ∈ puncturedDiscBase S_ch.toThickened.genus S_ch.genus_pos →
      scaleHandle p ∈ puncturedDiscBase S_ch.toThickened.genus S_ch.genus_pos := fun hp => hp
  -- Define `F_new` and `W_new = W_left ∪ W_right`:
  let F_right : Euc4 → M := fun z =>
    Φ (r_ch.attachingBoundary.chart (p1bStep3A_extPolarCollarMap η δ_col ρ_tor Λ sgn_ch (TW (fplus_scaleV δ_s z))))
  let F_new : Euc4 → M := fun z =>
    if ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - 5 * δ_s / 8 then S_ch.baseMap (fplus_scaleV δ_s z) else F_right z
  let W_left : Set Euc4 := (fplus_scaleV δ_s ⁻¹' S_ch.baseOpenDom) ∩
    {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 - δ_s / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ < 5 / 4}
  let W_right : Set Euc4 := {z : Euc4 | 1 - 7 * δ_s / 8 < ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ < 1 + δ_col / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 5 / 4}
  let W_new : Set Euc4 := W_left ∪ W_right
  have hWl_o : IsOpen W_left :=
    (S_ch.isOpen_baseOpenDom.preimage hsc_cd.continuous).inter
      ((isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
        (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
  have hWr_o : IsOpen W_right :=
    (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
      ((isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
        (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
  have hWnew_o : IsOpen W_new := hWl_o.union hWr_o
  -- Exact agreement on overlap `W_left ∩ W_right`!
  have hoverlap : ∀ z ∈ W_left ∩ W_right, S_ch.baseMap (fplus_scaleV δ_s z) = F_right z := by
    intro z ⟨⟨_, hz_lt, _⟩, hz_gt, _, hv_lt⟩
    have hσ : fplus_scaleSigma δ_s ‖(euc4ToEuc2Prod z).1‖ = 1 / 2 :=
      fplus_scaleSigma_eq_half hδs0 hz_gt.le hz_lt.le
    have hv_sc : ‖(euc4ToEuc2Prod (fplus_scaleV δ_s z)).2‖ ≤ 1 := by
      rw [fplus_scaleV_snd, hσ, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith
    let p : StandardHandle :=
      (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
       ⟨(euc4ToEuc2Prod (fplus_scaleV δ_s z)).2, mem_closedBall_zero_iff.mpr hv_sc⟩)
    have hsc_eq : fplus_scaleV δ_s z = handleToEuc4 p := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (fplus_scaleV δ_s z)]
      exact congrArg euc2ProdToEuc4 (Prod.ext (fplus_scaleV_fst δ_s z) rfl)
    rw [hsc_eq, hSch_col p (by change 1 - η_col ≤ ‖(euc4ToEuc2Prod z).1‖; linarith)]
    dsimp only [F_right]; rw [hsc_eq]
    congr 2
    exact (p1bStep3A_extPolarCollarMap_eq_polar (by
      rw [hTW_norm]; change ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ_col / 2; dsimp [δ_col]; linarith)).symm
  have hFnew_left : ∀ z ∈ W_left, F_new z = S_ch.baseMap (fplus_scaleV δ_s z) := by
    intro z hz
    dsimp only [F_new]; split_ifs with hle
    · rfl
    · exact (hoverlap z ⟨hz, by linarith [not_le.mp hle], by linarith [hz.2.1, hδc0], hz.2.2⟩).symm
  have hFnew_right : ∀ z ∈ W_right, F_new z = F_right z := by
    intro z hz
    dsimp only [F_new]; split_ifs with hle
    · -- Wait: on `W_right` with `‖u‖ ≤ 1 - 5 δ_s / 8`, does `fplus_scaleV δ_s z ∈ S_ch.baseOpenDom`? YES!
      -- Because `‖(scaleV z).2‖ ≤ 1` (`σ = 1/2`) and `1 - 7 δ_s / 8 < ‖u‖ ≤ 1 - 5 δ_s / 8`, so `scaleV z = handleToEuc4 p`
      -- with `p ∈ puncturedDiscBase ⊆ baseOpenDom`!
      have hσ : fplus_scaleSigma δ_s ‖(euc4ToEuc2Prod z).1‖ = 1 / 2 :=
        fplus_scaleSigma_eq_half hδs0 hz.1.le (by linarith)
      have hv_sc : ‖(euc4ToEuc2Prod (fplus_scaleV δ_s z)).2‖ ≤ 1 := by
        rw [fplus_scaleV_snd, hσ, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith [hz.2.2]
      let p : StandardHandle :=
        (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
         ⟨(euc4ToEuc2Prod (fplus_scaleV δ_s z)).2, mem_closedBall_zero_iff.mpr hv_sc⟩)
      have hsc_eq : fplus_scaleV δ_s z = handleToEuc4 p := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod (fplus_scaleV δ_s z)]
        exact congrArg euc2ProdToEuc4 (Prod.ext (fplus_scaleV_fst δ_s z) rfl)
      have hp_mem : p ∈ puncturedDiscBase S_ch.toThickened.genus S_ch.genus_pos := by
        intro j; by_contra hlt; push Not at hlt
        have hlt' : ‖(p.1 : Euc2)‖ < 1 / 4 := punctureBall_norm_lt_quarter S_ch.genus_pos j (le_of_lt hlt)
        change ‖(euc4ToEuc2Prod z).1‖ < 1 / 4 at hlt'; linarith [hz.1, hδs_η, hη1]
      have hz_dom : fplus_scaleV δ_s z ∈ S_ch.baseOpenDom := by
        rw [hsc_eq]; exact S_ch.base_subset_dom ⟨p, hp_mem, rfl⟩
      exact hoverlap z ⟨⟨hz_dom, by linarith, hz.2.2⟩, hz⟩
    · rfl
  -- Smoothness and bijective derivative of `F_new` on `W_new`:
  have hFnew_reg : ∀ z ∈ W_new, ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_new z ∧
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F_new z) ∘ F_new) z) := by
    intro z hz
    rcases hz with hzL | hzR
    · have hev : F_new =ᶠ[𝓝 z] (S_ch.baseMap ∘ fplus_scaleV δ_s) :=
        Filter.eventually_of_mem (hWl_o.mem_nhds hzL) fun q hq => hFnew_left q hq
      have hcd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (S_ch.baseMap ∘ fplus_scaleV δ_s) z :=
        (S_ch.contMDiffOn_baseMap.contMDiffAt (S_ch.isOpen_baseOpenDom.mem_nhds hzL.1)).comp z
          hsc_cd.contMDiff.contMDiffAt
      refine ⟨hcd.congr_of_eventuallyEq hev, ?_⟩
      have hEqz : F_new z = S_ch.baseMap (fplus_scaleV δ_s z) := hFnew_left z hzL
      have hev_c : (chartAt Euc4 (F_new z) ∘ F_new) =ᶠ[𝓝 z]
          ((chartAt Euc4 (S_ch.baseMap (fplus_scaleV δ_s z)) ∘ S_ch.baseMap) ∘ fplus_scaleV δ_s) := by
        rw [hEqz]; exact hev.mono fun q hq => congrArg (chartAt Euc4 _) hq
      rw [hev_c.fderiv_eq]
      have hdiff1 : DifferentiableAt ℝ (chartAt Euc4 (S_ch.baseMap (fplus_scaleV δ_s z)) ∘ S_ch.baseMap)
          (fplus_scaleV δ_s z) := by
        have hch := contMDiffAt_iff.mp
          (S_ch.contMDiffOn_baseMap.contMDiffAt (S_ch.isOpen_baseOpenDom.mem_nhds hzL.1))
        exact (hch.2.contDiffAt (by simp)).differentiableAt (by simp)
      have hdiff2 : DifferentiableAt ℝ (fplus_scaleV δ_s) z := hsc_cd.differentiable (by simp) z
      rw [fderiv_comp z hdiff1 hdiff2]
      exact (S_ch.bij_fderiv_baseMap _ hzL.1).comp (hsc_bij z)
    · have hev : F_new =ᶠ[𝓝 z] F_right :=
        Filter.eventually_of_mem (hWr_o.mem_nhds hzR) fun q hq => hFnew_right q hq
      set z1 := TW (fplus_scaleV δ_s z)
      set q := p1bStep3A_extPolarCollarMap η δ_col ρ_tor Λ sgn_ch z1
      have hqV := (hq_in_Vatt z (by linarith [hzR.1]) hzR.2.1.le hzR.2.2.le).1
      have hz1_U : z1 ∈ {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1 + 1 / 4 ∧ |(euc4ToEuc2Prod w).2 1| < 3 / 2} := by
        refine ⟨?_, ?_⟩
        · rw [hTW_norm, fplus_scaleV_fst]; linarith [hzR.2.1, hδc16]
        · rw [hTW_snd, fplus_scaleV_snd, PiLp.smul_apply, smul_eq_mul, abs_mul,
            abs_of_pos (by linarith [(fplus_scaleSigma_bounds δ_s ‖(euc4ToEuc2Prod z).1‖).1])]
          have hv1 : |(euc4ToEuc2Prod z).2 1| < 5 / 4 := (fplus_euc2_abs_le _ 1).trans_lt hzR.2.2
          nlinarith [(fplus_scaleSigma_bounds δ_s ‖(euc4ToEuc2Prod z).1‖).2, abs_nonneg ((euc4ToEuc2Prod z).2 1), hv1]
      have hext_at : ContDiffAt ℝ ∞ (p1bStep3A_extPolarCollarMap η δ_col ρ_tor Λ sgn_ch) (TW (fplus_scaleV δ_s z)) :=
        hext_cd.contDiffAt (hUext_o.mem_nhds hz1_U)
      have htwsc_cd : ContDiff ℝ ∞ (TW ∘ fplus_scaleV δ_s) := hTW_cd.comp hsc_cd
      have hinner_cd : ContDiffAt ℝ ∞
          (p1bStep3A_extPolarCollarMap η δ_col ρ_tor Λ sgn_ch ∘ (TW ∘ fplus_scaleV δ_s)) z :=
        hext_at.comp z htwsc_cd.contDiffAt
      obtain ⟨hatt_cd, hbij_att⟩ := localDiffeoAt_euc_contDiffAt_and_bij_A9 (hHatt_dif.localDiffeoAt q hqV.2.1)
      have hchart_cd : ContDiffAt ℝ ∞
          (r_ch.attachingBoundary.chart ∘
            (p1bStep3A_extPolarCollarMap η δ_col ρ_tor Λ sgn_ch ∘ (TW ∘ fplus_scaleV δ_s))) z :=
        hatt_cd.comp z hinner_cd
      have hΦ_at : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ (r_ch.attachingBoundary.chart q) :=
        hΦ_cd.contMDiffAt (hWo.mem_nhds hqV.2.2)
      have hFr_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_right z :=
        hΦ_at.comp z hchart_cd.contMDiffAt
      refine ⟨hFr_cd.congr_of_eventuallyEq hev, ?_⟩
      have hEqz : F_new z = F_right z := hFnew_right z hzR
      have hev_c : (chartAt Euc4 (F_new z) ∘ F_new) =ᶠ[𝓝 z]
          ((chartAt Euc4 (Φ (r_ch.attachingBoundary.chart q)) ∘ Φ) ∘
            (r_ch.attachingBoundary.chart ∘
              (p1bStep3A_extPolarCollarMap η δ_col ρ_tor Λ sgn_ch ∘ (TW ∘ fplus_scaleV δ_s)))) := by
        rw [hEqz]; exact hev.mono fun w hw => congrArg (chartAt Euc4 _) hw
      rw [hev_c.fderiv_eq]
      have hdΦ : DifferentiableAt ℝ (chartAt Euc4 (Φ (r_ch.attachingBoundary.chart q)) ∘ Φ)
          (r_ch.attachingBoundary.chart q) :=
        ((contMDiffAt_iff.mp hΦ_at).2.contDiffAt (by simp)).differentiableAt (by simp)
      have hdatt : DifferentiableAt ℝ r_ch.attachingBoundary.chart q := hatt_cd.differentiableAt (by simp)
      have hdext : DifferentiableAt ℝ (p1bStep3A_extPolarCollarMap η δ_col ρ_tor Λ sgn_ch) z1 :=
        hext_at.differentiableAt (by simp)
      have hdtw : DifferentiableAt ℝ TW (fplus_scaleV δ_s z) := hTW_cd.differentiable (by simp) _
      have hdsc : DifferentiableAt ℝ (fplus_scaleV δ_s) z := hsc_cd.differentiable (by simp) z
      have hdin : DifferentiableAt ℝ
          (p1bStep3A_extPolarCollarMap η δ_col ρ_tor Λ sgn_ch ∘ (TW ∘ fplus_scaleV δ_s)) z :=
        hinner_cd.differentiableAt (by simp)
      rw [fderiv_comp z hdΦ (hdatt.comp z hdin),
        fderiv_comp z hdatt hdin,
        fderiv_comp z hdext (hdtw.comp z hdsc), fderiv_comp z hdtw hdsc]
      exact (hΦ_bij _ hqV.2.2).comp (hbij_att.comp ((hext_bij z1 hz1_U).comp ((hTW_bij _).comp (hsc_bij z))))
  have hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_new W_new := fun z hz =>
    (hFnew_reg z hz).1.contMDiffWithinAt
  have hF_bij : ∀ z ∈ W_new, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_new z) ∘ F_new) z) := fun z hz =>
    (hFnew_reg z hz).2
  -- Coverage of `handleToEuc4 '' puncturedDiscBase`:
  have hBase_sub : handleToEuc4 '' puncturedDiscBase S_ch.toThickened.genus S_ch.genus_pos ⊆ W_new := by
    rintro _ ⟨p, hp, rfl⟩
    have hv_lt : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ < 5 / 4 := by
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      linarith [mem_closedBall_zero_iff.mp p.2.2]
    by_cases hlt : ‖(p.1 : Euc2)‖ < 1 - δ_s / 2
    · exact Or.inl ⟨by change fplus_scaleV δ_s (handleToEuc4 p) ∈ S_ch.baseOpenDom; rw [hscaleHandle_eq]; exact S_ch.base_subset_dom ⟨scaleHandle p, hscaleHandle_mem hp, rfl⟩,
        by simpa [handleToEuc4] using hlt, hv_lt⟩
    · exact Or.inr ⟨by simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [not_lt.mp hlt, hδs0],
        by simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [mem_closedBall_zero_iff.mp p.1.2, hδc0], hv_lt⟩
  -- Pointwise carrier helper for `F_new (handleToEuc4 p)`:
  have hFnew_base_chart : ∀ p : StandardHandle, p ∈ puncturedDiscBase S_ch.toThickened.genus S_ch.genus_pos →
      ∃ (q : complexTwoSpace),
        q.1 ∈ r_ch.sites.puncturedDisk ∧ ‖q.2‖ ≤ 3 * ρ_tor ∧
        F_new (handleToEuc4 p) = Φ (r_ch.chart (r_ch.sites.thickenedBase q)) ∧
        (q.2.re = (ρ_tor / 8) * (fplus_scaleSigma δ_s ‖(p.1 : Euc2)‖ * p.2.1 0)) ∧
        (q.2.im = 0 ↔ p.2.1 1 = 0) := by
    intro p hp
    have hσ_pos : 0 < fplus_scaleSigma δ_s ‖(p.1 : Euc2)‖ := by linarith [(fplus_scaleSigma_bounds δ_s ‖(p.1 : Euc2)‖).1]
    have hσ_le : fplus_scaleSigma δ_s ‖(p.1 : Euc2)‖ ≤ 1 := (fplus_scaleSigma_bounds δ_s ‖(p.1 : Euc2)‖).2
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ 1 - 5 * δ_s / 8
    · have hF : F_new (handleToEuc4 p) = S_ch.baseMap (handleToEuc4 (scaleHandle p)) := by
        dsimp only [F_new]; rw [ite_eq_left (by simpa [handleToEuc4] using hle), hscaleHandle_eq]
      obtain ⟨u', hu'_av, hbase_eq⟩ := hSch_base (scaleHandle p) (hscaleHandle_mem hp)
      let z_arg := TW (handleToEuc4 (u', (scaleHandle p).2))
      let q := p1bStep3_polarCollarMap η ρ_tor sgn_ch z_arg
      have hz_u1 : ‖(euc4ToEuc2Prod z_arg).1‖ ≤ 1 := by
        rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp u'.2
      have hz_v1 : ‖(euc4ToEuc2Prod z_arg).2‖ ≤ 1 := by
        rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp (scaleHandle p).2.2
      have hq_av : ∀ s ∈ r_ch.sites.sites, s.radius ≤ ‖euc2ToComplex_A9 (euc4ToEuc2Prod z_arg).1 - s.center‖ := by
        intro s hs
        by_cases hu_in : ‖u'.1‖ ≤ 1 - η / 2
        · have hTW_fix : z_arg = handleToEuc4 (u', (scaleHandle p).2) :=
            hTW_id _ (by simp [handleToEuc4, hu_in])
          rw [hTW_fix]; simpa [handleToEuc4] using hu'_av s hs
        · have hnorm_gt : 1 - η / 2 < ‖euc2ToComplex_A9 (euc4ToEuc2Prod z_arg).1‖ := by
            rw [LinearIsometryEquiv.norm_map, hTW_norm]; simpa [handleToEuc4] using lt_of_not_ge hu_in
          have htri : ‖euc2ToComplex_A9 (euc4ToEuc2Prod z_arg).1‖ ≤
              ‖s.center‖ + ‖euc2ToComplex_A9 (euc4ToEuc2Prod z_arg).1 - s.center‖ := by
            calc ‖euc2ToComplex_A9 (euc4ToEuc2Prod z_arg).1‖ =
                ‖s.center + (euc2ToComplex_A9 (euc4ToEuc2Prod z_arg).1 - s.center)‖ := by ring_nf
              _ ≤ _ := norm_add_le _ _
          linarith [hη_sites s hs, s.radius_pos, hnorm_gt, htri]
      obtain ⟨hq_pd, hq_n⟩ := fplus_polarCollarMap_handle_mem_pd hη0 hη1 hρ0 hρ_η hsgn_ch hη_sites hz_u1 hz_v1 hq_av
      refine ⟨q, hq_pd, by linarith, hF.trans hbase_eq, ?_, ?_⟩
      · rw [fplus_polarCollarMap_re, hTW_snd]; simp [handleToEuc4, scaleHandle]
      · rw [fplus_polarCollarMap_im_eq_zero_iff hρ0 hsgn_ch
            ((fplus_euc2_abs_le _ 1).trans (hz_v1.trans (by norm_num))), hTW_snd]
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, scaleHandle, PiLp.smul_apply, smul_eq_mul]
        exact ⟨fun h0 => (mul_eq_zero.mp h0).resolve_left hσ_pos.ne', fun h0 => by rw [h0, mul_zero]⟩
    · have hgt : 1 - 5 * δ_s / 8 < ‖(p.1 : Euc2)‖ := lt_of_not_ge hle
      have hF : F_new (handleToEuc4 p) = F_right (handleToEuc4 p) := by
        dsimp only [F_new]; rw [ite_eq_right (by simpa [handleToEuc4] using hle)]
      let z_arg := TW (fplus_scaleV δ_s (handleToEuc4 p))
      let q := p1bStep3A_extPolarCollarMap η δ_col ρ_tor Λ sgn_ch z_arg
      obtain ⟨_, _, hq_n, hq_pd_fn⟩ := hq_in_Vatt (handleToEuc4 p)
        (by simp [handleToEuc4]; linarith) (by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.1.2, hδc0])
        (by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.2.2])
      obtain ⟨hq_pd, _⟩ := hq_pd_fn (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
      have hz_u : ‖(euc4ToEuc2Prod z_arg).1‖ ≤ 1 + 1 / 4 := by
        rw [hTW_norm, fplus_scaleV_fst]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        linarith [mem_closedBall_zero_iff.mp p.1.2]
      have hz_v1 : |(euc4ToEuc2Prod z_arg).2 1| ≤ 3 / 2 := by
        rw [hTW_snd, fplus_scaleV_snd]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul]
        rw [abs_mul, abs_of_pos hσ_pos]
        have : |p.2.1 1| ≤ 1 := (fplus_euc2_abs_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
        nlinarith [hσ_le, abs_nonneg (p.2.1 1)]
      refine ⟨q, hq_pd, hq_n, ?_, ?_, ?_⟩
      · rw [hF]; dsimp only [F_right]; rw [r_ch.attachingBoundary_eq]; rfl
      · rw [fplus_extPolarCollarMap_re, hTW_snd, fplus_scaleV_snd]; simp [handleToEuc4]
      · rw [p1bStep3A_extPolarCollarMap_im_eq_zero_iff hη0 hδc0 hρ0 hΛ0 hΛ2 hsgn_ch hz_u hz_v1,
          hTW_snd, fplus_scaleV_snd]
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul]
        exact ⟨fun h0 => (mul_eq_zero.mp h0).resolve_left hσ_pos.ne', fun h0 => by rw [h0, mul_zero]⟩
  -- Global injectivity of `F_new` on `handleToEuc4 '' puncturedDiscBase`:
  have hF_inj : Set.InjOn F_new (handleToEuc4 '' puncturedDiscBase S_ch.toThickened.genus S_ch.genus_pos) := by
    -- Helper: injectivity of `F_right` on handles with `1 - δ_s ≤ ‖p.1‖`:
    have hFr_inj : ∀ p₁ p₂ : StandardHandle, 1 - δ_s ≤ ‖(p₁.1 : Euc2)‖ → 1 - δ_s ≤ ‖(p₂.1 : Euc2)‖ →
        F_right (handleToEuc4 p₁) = F_right (handleToEuc4 p₂) → handleToEuc4 p₁ = handleToEuc4 p₂ := by
      intro p₁ p₂ h1 h2 hEq
      have hq1 := (hq_in_Vatt (handleToEuc4 p₁) (by simpa [handleToEuc4] using h1)
        (by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p₁.1.2, hδc0])
        (by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p₁.2.2])).1
      have hq2 := (hq_in_Vatt (handleToEuc4 p₂) (by simpa [handleToEuc4] using h2)
        (by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p₂.1.2, hδc0])
        (by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p₂.2.2])).1
      have hch_eq := hΦ_inj hq1.2.2 hq2.2.2 hEq
      have hq_eq := hHatt_dif.injOn hq1.2.1 hq2.2.1 hch_eq
      have htw_eq : TW (fplus_scaleV δ_s (handleToEuc4 p₁)) = TW (fplus_scaleV δ_s (handleToEuc4 p₂)) :=
        hext_inj
          ⟨by rw [hTW_norm, fplus_scaleV_fst]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p₁.1.2,
           by rw [hTW_snd, hscaleHandle_eq]; simpa [handleToEuc4] using
             ((fplus_euc2_abs_le (scaleHandle p₁).2.1 1).trans (mem_closedBall_zero_iff.mp (scaleHandle p₁).2.2)).trans (by norm_num)⟩
          ⟨by rw [hTW_norm, fplus_scaleV_fst]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p₂.1.2,
           by rw [hTW_snd, hscaleHandle_eq]; simpa [handleToEuc4] using
             ((fplus_euc2_abs_le (scaleHandle p₂).2.1 1).trans (mem_closedBall_zero_iff.mp (scaleHandle p₂).2.2)).trans (by norm_num)⟩
          hq_eq
      exact fplus_scaleV_injective δ_s (hTW_inj htw_eq)
    -- Cross-case helper: `‖p₁.1‖ ≤ 1 - 5 δ_s / 8` and `1 - 5 δ_s / 8 < ‖p₂.1‖` is impossible!
    have hcross : ∀ p₁ p₂ : StandardHandle,
        p₁ ∈ puncturedDiscBase S_ch.toThickened.genus S_ch.genus_pos →
        p₂ ∈ puncturedDiscBase S_ch.toThickened.genus S_ch.genus_pos →
        ‖(p₁.1 : Euc2)‖ ≤ 1 - 5 * δ_s / 8 → 1 - 5 * δ_s / 8 < ‖(p₂.1 : Euc2)‖ →
        F_new (handleToEuc4 p₁) ≠ F_new (handleToEuc4 p₂) := by
      intro p₁ p₂ hp₁ _ h1le h2gt hEq
      by_cases h1gt : 1 - 7 * δ_s / 8 < ‖(p₁.1 : Euc2)‖
      · have hz1R : handleToEuc4 p₁ ∈ W_right :=
          ⟨by simpa [handleToEuc4] using h1gt,
           by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p₁.1.2, hδc0],
           by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p₁.2.2]⟩
        have hz2R : handleToEuc4 p₂ ∈ W_right :=
          ⟨by simp [handleToEuc4]; linarith,
           by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p₂.1.2, hδc0],
           by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p₂.2.2]⟩
        rw [hFnew_right _ hz1R, hFnew_right _ hz2R] at hEq
        have heq_p := hFr_inj p₁ p₂ (by linarith) (by linarith) hEq
        have h12 : p₁.1.1 = p₂.1.1 := by simpa [handleToEuc4] using congrArg (fun q => (euc4ToEuc2Prod q).1) heq_p
        rw [h12] at h1le; linarith
      · have h1small : ‖(p₁.1 : Euc2)‖ ≤ 1 - 7 * δ_s / 8 := not_lt.mp h1gt
        have hF1 : F_new (handleToEuc4 p₁) = S_ch.baseMap (handleToEuc4 (scaleHandle p₁)) := by
          dsimp only [F_new]; rw [ite_eq_left (by simpa [handleToEuc4] using h1le), hscaleHandle_eq]
        have hF2 : F_new (handleToEuc4 p₂) = F_right (handleToEuc4 p₂) := by
          dsimp only [F_new]; rw [ite_eq_right (by simpa [handleToEuc4] using not_le.mpr h2gt)]
        obtain ⟨u₁', hu₁'_av, hbase1⟩ := hSch_base (scaleHandle p₁) (hscaleHandle_mem hp₁)
        -- Key: `‖u₁'.1‖ ≤ 1 - 7 δ_s / 8` (by `hSch_col` + `S_ch.injOn_base` when `‖u₁'.1‖ ≥ 1 - η_col`!)
        have hu₁'_le : ‖(u₁' : Euc2)‖ ≤ 1 - 7 * δ_s / 8 := by
          by_cases hge : 1 - η_col ≤ ‖(u₁' : Euc2)‖
          · let p₁' : StandardHandle := (u₁', (scaleHandle p₁).2)
            have hp₁'_mem : p₁' ∈ puncturedDiscBase S_ch.toThickened.genus S_ch.genus_pos := by
              intro j; by_contra hlt; push Not at hlt
              have := punctureBall_norm_lt_quarter S_ch.genus_pos j (le_of_lt hlt)
              change ‖(u₁' : Euc2)‖ < 1 / 4 at this; linarith [hge, hηcol_le, hη1]
            have hEq_b : S_ch.baseMap (handleToEuc4 p₁') = S_ch.baseMap (handleToEuc4 (scaleHandle p₁)) := by
              rw [hSch_col p₁' hge, hbase1]; dsimp only [p₁']; rw [r_ch.attachingBoundary_eq]; rfl
            have hEq_h := S_ch.injOn_base ⟨p₁', hp₁'_mem, rfl⟩ ⟨scaleHandle p₁, hscaleHandle_mem hp₁, rfl⟩ hEq_b
            have hu_eq : u₁'.1 = p₁.1.1 := by
              simpa [handleToEuc4, p₁', scaleHandle] using congrArg (fun q => (euc4ToEuc2Prod q).1) hEq_h
            rw [hu_eq]; exact h1small
          · linarith [not_le.mp hge, hδs_col]
        -- Compare `q₁` and `q₂` via `hΦ_inj` and `e_r.injOn`:
        let z₁_arg := TW (handleToEuc4 (u₁', (scaleHandle p₁).2))
        let q₁ := p1bStep3_polarCollarMap η ρ_tor sgn_ch z₁_arg
        let z₂_arg := TW (fplus_scaleV δ_s (handleToEuc4 p₂))
        let q₂ := p1bStep3A_extPolarCollarMap η δ_col ρ_tor Λ sgn_ch z₂_arg
        have hz1_av : ∀ s ∈ r_ch.sites.sites, s.radius ≤ ‖euc2ToComplex_A9 (euc4ToEuc2Prod z₁_arg).1 - s.center‖ := by
          intro s hs
          by_cases hu_in : ‖u₁'.1‖ ≤ 1 - η / 2
          · have hTW_fix : z₁_arg = handleToEuc4 (u₁', (scaleHandle p₁).2) :=
              hTW_id _ (by simp [handleToEuc4, hu_in])
            rw [hTW_fix]; simpa [handleToEuc4] using hu₁'_av s hs
          · have hnorm_gt : 1 - η / 2 < ‖euc2ToComplex_A9 (euc4ToEuc2Prod z₁_arg).1‖ := by
              rw [LinearIsometryEquiv.norm_map, hTW_norm]; simpa [handleToEuc4] using lt_of_not_ge hu_in
            have htri : ‖euc2ToComplex_A9 (euc4ToEuc2Prod z₁_arg).1‖ ≤
                ‖s.center‖ + ‖euc2ToComplex_A9 (euc4ToEuc2Prod z₁_arg).1 - s.center‖ := by
              calc ‖euc2ToComplex_A9 (euc4ToEuc2Prod z₁_arg).1‖ =
                  ‖s.center + (euc2ToComplex_A9 (euc4ToEuc2Prod z₁_arg).1 - s.center)‖ := by ring_nf
                _ ≤ _ := norm_add_le _ _
            linarith [hη_sites s hs, s.radius_pos, hnorm_gt, htri]
        obtain ⟨hq1_pd, hq1_n⟩ := fplus_polarCollarMap_handle_mem_pd hη0 hη1 hρ0 hρ_η hsgn_ch hη_sites
          (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp u₁'.2)
          (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp (scaleHandle p₁).2.2) hz1_av
        obtain ⟨_, _, hq2_n, hq2_pd_fn⟩ := hq_in_Vatt (handleToEuc4 p₂)
          (by simp [handleToEuc4]; linarith) (by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p₂.1.2, hδc0])
          (by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p₂.2.2])
        obtain ⟨hq2_pd, _⟩ := hq2_pd_fn (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p₂.1.2)
        have hm1 : r_ch.sites.thickenedBase q₁ ∈ e_r.source ∩ r_ch.chart ⁻¹' W :=
          htube_sub ⟨hU_sub (r_ch.sites.plane_mem_surface hq1_pd), mem_ball_zero_iff.mpr (by change ‖q₁.2‖ < ρ_tube; linarith)⟩
        have hm2 : r_ch.sites.thickenedBase q₂ ∈ e_r.source ∩ r_ch.chart ⁻¹' W :=
          htube_sub ⟨hU_sub (r_ch.sites.plane_mem_surface hq2_pd), mem_ball_zero_iff.mpr (by change ‖q₂.2‖ < ρ_tube; linarith)⟩
        have hEq_ch : Φ (r_ch.chart (r_ch.sites.thickenedBase q₁)) = Φ (r_ch.chart (r_ch.sites.thickenedBase q₂)) := by
          rw [← hbase1, ← hF1, hEq, hF2]; dsimp only [F_right]; rw [r_ch.attachingBoundary_eq]; rfl
        have hEq_tb : r_ch.sites.thickenedBase q₁ = r_ch.sites.thickenedBase q₂ :=
          e_r.injOn hm1.1 hm2.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hΦ_inj hm1.2 hm2.2 hEq_ch)
        have hq_eq : q₁ = q₂ := by
          have hEq_tb' : (r_ch.sites.planeInclusion q₁.1, q₁.2) = (r_ch.sites.planeInclusion q₂.1, q₂.2) := hEq_tb
          exact Prod.ext
            (r_ch.sites.diffeoOn_planeInclusion.injOn (r_ch.sites.puncturedDisk_subset_chart hq1_pd)
              (r_ch.sites.puncturedDisk_subset_chart hq2_pd)
              (congrArg (fun x : r_ch.sites.ambientSurface × ℂ => x.1) hEq_tb'))
            (congrArg (fun x : r_ch.sites.ambientSurface × ℂ => x.2) hEq_tb')
        -- Since `‖z₁_arg.1‖ = ‖u₁'.1‖ ≤ 1 - 7 δ_s / 8 ≤ 1 - δ_col / 2`, `q₁ = extPolar z₁_arg`!
        have hq1_ext : q₁ = p1bStep3A_extPolarCollarMap η δ_col ρ_tor Λ sgn_ch z₁_arg :=
          (p1bStep3A_extPolarCollarMap_eq_polar (by rw [hTW_norm]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp [δ_col]; linarith)).symm
        have hz_eq : z₁_arg = z₂_arg := hext_inj
          ⟨by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp u₁'.2,
           by rw [hTW_snd]; simpa [handleToEuc4] using
             ((fplus_euc2_abs_le (scaleHandle p₁).2.1 1).trans (mem_closedBall_zero_iff.mp (scaleHandle p₁).2.2)).trans (by norm_num)⟩
          ⟨by rw [hTW_norm, fplus_scaleV_fst]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p₂.1.2,
           by rw [hTW_snd, hscaleHandle_eq]; simpa [handleToEuc4] using
             ((fplus_euc2_abs_le (scaleHandle p₂).2.1 1).trans (mem_closedBall_zero_iff.mp (scaleHandle p₂).2.2)).trans (by norm_num)⟩
          (hq1_ext.symm.trans hq_eq)
        have hnorm_eq : ‖(u₁' : Euc2)‖ = ‖(p₂.1 : Euc2)‖ := by
          have h0 := congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hz_eq
          dsimp only [z₁_arg, z₂_arg] at h0
          rw [hTW_norm, hTW_norm, fplus_scaleV_fst] at h0
          simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h0
        linarith
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    by_cases h1 : ‖(p₁.1 : Euc2)‖ ≤ 1 - 5 * δ_s / 8
    · by_cases h2 : ‖(p₂.1 : Euc2)‖ ≤ 1 - 5 * δ_s / 8
      · have hF1 : F_new (handleToEuc4 p₁) = S_ch.baseMap (fplus_scaleV δ_s (handleToEuc4 p₁)) := by
          dsimp only [F_new]; rw [ite_eq_left (by simpa [handleToEuc4] using h1)]
        have hF2 : F_new (handleToEuc4 p₂) = S_ch.baseMap (fplus_scaleV δ_s (handleToEuc4 p₂)) := by
          dsimp only [F_new]; rw [ite_eq_left (by simpa [handleToEuc4] using h2)]
        rw [hF1, hF2, hscaleHandle_eq, hscaleHandle_eq] at hEq
        have hsc := S_ch.injOn_base ⟨scaleHandle p₁, hscaleHandle_mem hp₁, rfl⟩
          ⟨scaleHandle p₂, hscaleHandle_mem hp₂, rfl⟩ hEq
        rw [← hscaleHandle_eq, ← hscaleHandle_eq] at hsc
        exact fplus_scaleV_injective δ_s hsc
      · exact absurd hEq (hcross p₁ p₂ hp₁ hp₂ h1 (lt_of_not_ge h2))
    · by_cases h2 : ‖(p₂.1 : Euc2)‖ ≤ 1 - 5 * δ_s / 8
      · exact absurd hEq.symm (hcross p₂ p₁ hp₂ hp₁ h2 (lt_of_not_ge h1))
      · have hF1 : F_new (handleToEuc4 p₁) = F_right (handleToEuc4 p₁) := by
          dsimp only [F_new]; rw [ite_eq_right (by simpa [handleToEuc4] using h1)]
        have hF2 : F_new (handleToEuc4 p₂) = F_right (handleToEuc4 p₂) := by
          dsimp only [F_new]; rw [ite_eq_right (by simpa [handleToEuc4] using h2)]
        rw [hF1, hF2] at hEq
        exact hFr_inj p₁ p₂ (by linarith [not_le.mp h1]) (by linarith [not_le.mp h2]) hEq
  -- Inner agreement on `‖u‖ ≤ 1/2`:
  have hF_eq_in : ∀ z ∈ W_new, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 2 → F_new z = S_ch.baseMap z := by
    intro z _ hle
    have hle1 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ_s := by linarith [hδs_η, hη1]
    dsimp only [F_new]; rw [ite_eq_left (by linarith [hδs0]), fplus_scaleV_eq_id_of_le hδs0 hle1]
  -- Exact boundary preservation `F_new (handleToEuc4 p.1) = b_ch.map p`!
  have hF_b' : ∀ p : attachingRegion, F_new (handleToEuc4 p.1) = b_ch.map p := by
    intro p
    have hu1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hF : F_new (handleToEuc4 p.1) = F_right (handleToEuc4 p.1) := by
      dsimp only [F_new]; rw [ite_eq_right (by simp [handleToEuc4, hu1]; linarith [hδs0])]
    have hsc_id : fplus_scaleV δ_s (handleToEuc4 p.1) = handleToEuc4 p.1 :=
      fplus_scaleV_eq_id_of_ge hδs0 (by simp [handleToEuc4, hu1]; linarith [hδs0])
    have hb_eq : b_ch.map p = S_ch.baseMap (handleToEuc4 p.1) := (S_ch.agrees_b p).symm
    rw [hb_eq, hSch_col p.1 (by linarith [hu1, hηcol0]), hF]; dsimp only [F_right]; rw [hsc_id]
    congr 2
    set w := TW (handleToEuc4 p.1)
    have hwn : ‖(euc4ToEuc2Prod w).1‖ = 1 := by rw [hTW_norm]; simpa [handleToEuc4] using hu1
    have hgt1 : ¬ (‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ_col / 2) := by rw [hwn]; linarith [hδc0]
    have hgt2 : 1 - η / 2 < ‖(euc4ToEuc2Prod w).1‖ := by rw [hwn]; linarith [hη0]
    unfold p1bStep3A_extPolarCollarMap; rw [ite_eq_right hgt1, p1bStep3_polarCollarMap_eq_outer hgt2]
    have hchi_ext : p1bStep3A_extChi δ_col ‖(euc4ToEuc2Prod w).1‖ = 1 :=
      p1bStep3A_extChi_one hδc0 (by rw [hwn]; linarith [hδc0])
    have hchi_pol : p1bStep3_collarChi η ‖(euc4ToEuc2Prod w).1‖ = 1 :=
      p1bStep3_collarChi_one hη0 (by rw [hwn]; linarith [hη0])
    have hrn_eq : p1bStep3A_extRadNorm2D δ_col ρ_tor Λ sgn_ch ‖(euc4ToEuc2Prod w).1‖ ((euc4ToEuc2Prod w).2 1) =
        p1bStep3_radNorm2D η ρ_tor sgn_ch ‖(euc4ToEuc2Prod w).1‖ ((euc4ToEuc2Prod w).2 1) := by
      unfold p1bStep3A_extRadNorm2D p1bStep3A_extAmp p1bStep3_radNorm2D
      rw [hchi_ext, hchi_pol, hwn]; ext <;> ring
    simp only [hrn_eq]
  -- Disjointness from `K`:
  have hF_K : Disjoint (F_new '' (handleToEuc4 '' puncturedDiscBase S_ch.toThickened.genus S_ch.genus_pos)) K := by
    refine hW_K.mono_left ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨q, hq_pd, hq_n, hEq, _, _⟩ := hFnew_base_chart p hp
    rw [hEq]
    exact mem_image_of_mem Φ (htube_sub ⟨hU_sub (r_ch.sites.plane_mem_surface hq_pd),
      mem_ball_zero_iff.mpr (by change ‖q.2‖ < ρ_tube; linarith)⟩).2
  -- Torus helper for `S_ext.torusMap = S_ch.torusMap`:
  have htor_norm : ∀ (j : Fin S_ch.toThickened.genus) (z : Euc4), z ∈ modelPuncturedTorus4D →
      let pinched := p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * (ρ_tor / 8)) (ρ_tor / 8) sgn_ch
      (pinched z).1 ∈ puncturedTorus ∧ ‖(pinched z).2‖ ≤ ρ_tor / 8 := by
    intro j z hz pinched
    rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq_t, -⟩, rfl⟩
    refine ⟨p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam8_0 hlam8_1 hq_t v, ?_⟩
    have hv_eq : torusThickInvV (torusThickMap θ.1 φ.1 v.1) = v.1 :=
      (torusThickMap_wide_inv_ext (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
        ((mem_closedBall_zero_iff.mp v.2).trans_lt (by norm_num))).2.2.2
    change ‖p1bStep3_normalSign sgn_ch ((ρ_tor / 8) • euc2ToComplex_A9 (torusThickInvV (torusThickMap θ.1 φ.1 v.1)))‖ ≤ ρ_tor / 8
    rw [hv_eq, fplus_normalSign_norm hsgn_ch, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ρ_tor / 8),
      LinearIsometryEquiv.norm_map]
    nlinarith [mem_closedBall_zero_iff.mp v.2, hρ0]
  -- Disjointness of outer base `{1/2 < ‖p.1‖}` from all handle tori:
  have hF_disj_tor : ∀ j : Fin S_ch.toThickened.genus,
      Disjoint (F_new '' (handleToEuc4 '' {p : StandardHandle | (1 / 2 : ℝ) < ‖(p.1 : Euc2)‖}))
        (S_ch.torusMap j '' modelPuncturedTorus4D) := by
    intro j
    rw [Set.disjoint_left]
    rintro y ⟨_, ⟨p, hp_half, rfl⟩, rfl⟩ ⟨z, hz_tor, hEq⟩
    have hp_gt : (1 / 2 : ℝ) < ‖(p.1 : Euc2)‖ := hp_half
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ 1 - 5 * δ_s / 8
    · have hF : F_new (handleToEuc4 p) = S_ch.baseMap (handleToEuc4 (scaleHandle p)) := by
        dsimp only [F_new]; rw [ite_eq_left (by simpa [handleToEuc4] using hle), hscaleHandle_eq]
      have hp_mem : scaleHandle p ∈ puncturedDiscBase S_ch.toThickened.genus S_ch.genus_pos := by
        intro l; by_contra hlt; push Not at hlt
        have := punctureBall_norm_lt_quarter S_ch.genus_pos l (le_of_lt hlt)
        change ‖(p.1 : Euc2)‖ < 1 / 4 at this; linarith [hp_gt]
      have hmem_inter : S_ch.baseMap (handleToEuc4 (scaleHandle p)) ∈
          (S_ch.baseMap '' (handleToEuc4 '' puncturedDiscBase S_ch.toThickened.genus S_ch.genus_pos)) ∩
            (S_ch.torusMap j '' modelPuncturedTorus4D) :=
        ⟨⟨handleToEuc4 (scaleHandle p), ⟨scaleHandle p, hp_mem, rfl⟩, rfl⟩, ⟨z, hz_tor, hEq.trans hF⟩⟩
      rw [S_ch.base_inter_torus j] at hmem_inter
      rcases hmem_inter with ⟨_, ⟨p_s, hp_s, rfl⟩, hEq_s⟩
      have hps_mem : p_s ∈ puncturedDiscBase S_ch.toThickened.genus S_ch.genus_pos :=
        punctureSeam_subset_puncturedDiscBase S_ch.genus_pos j hp_s
      have hEq_h := S_ch.injOn_base ⟨p_s, hps_mem, rfl⟩ ⟨scaleHandle p, hp_mem, rfl⟩ hEq_s
      have hu_eq : p_s.1.1 = p.1.1 := by simpa [handleToEuc4, scaleHandle] using congrArg (fun q => (euc4ToEuc2Prod q).1) hEq_h
      have := punctureBall_norm_lt_quarter S_ch.genus_pos j (le_of_eq hp_s)
      rw [hu_eq] at this; linarith [hp_gt]
    · have hF : F_new (handleToEuc4 p) = F_right (handleToEuc4 p) := by
        dsimp only [F_new]; rw [ite_eq_right (by simpa [handleToEuc4] using hle)]
      set q := p1bStep3A_extPolarCollarMap η δ_col ρ_tor Λ sgn_ch (TW (fplus_scaleV δ_s (handleToEuc4 p)))
      obtain ⟨_, _, hq_n, hq_pd_fn⟩ := hq_in_Vatt (handleToEuc4 p)
        (by simp [handleToEuc4]; linarith [not_le.mp hle])
        (by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.1.2, hδc0])
        (by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.2.2])
      obtain ⟨hq_pd, hq_gt⟩ := hq_pd_fn (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
      let pinched := p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * (ρ_tor / 8)) (ρ_tor / 8) sgn_ch
      obtain ⟨hz_pt, hz_w⟩ := htor_norm j z hz_tor
      have hm1 : r_ch.sites.thickenedBase q ∈ e_r.source ∩ r_ch.chart ⁻¹' W :=
        htube_sub ⟨hU_sub (r_ch.sites.plane_mem_surface hq_pd), mem_ball_zero_iff.mpr (by change ‖q.2‖ < ρ_tube; linarith)⟩
      have hm2 : Prod.map (r_ch.sites.torusInclusion (e_ch j).1) id (pinched z) ∈ e_r.source ∩ r_ch.chart ⁻¹' W :=
        htube_sub ⟨hU_sub (r_ch.sites.torus_mem_surface (e_ch j).2 _ hz_pt), mem_ball_zero_iff.mpr (by change ‖(pinched z).2‖ < ρ_tube; linarith)⟩
      have hEq_ch : Φ (r_ch.chart (Prod.map (r_ch.sites.torusInclusion (e_ch j).1) id (pinched z))) =
          Φ (r_ch.chart (r_ch.sites.thickenedBase q)) := by
        rw [← hSch_tor j z, hEq, hF]; dsimp only [F_right]; rw [r_ch.attachingBoundary_eq]; rfl
      have hEq_tb : Prod.map (r_ch.sites.torusInclusion (e_ch j).1) id (pinched z) = r_ch.sites.thickenedBase q :=
        e_r.injOn hm2.1 hm1.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hΦ_inj hm2.2 hm1.2 hEq_ch)
      obtain ⟨x, hx_u, hx_q, _⟩ := r_ch.sites.exists_circle_coordinates (e_ch j).2 hq_pd.2 hz_pt (congrArg Prod.fst hEq_tb).symm
      have hq_lt : ‖q.1‖ < 1 - η := by
        rw [hx_q, ScaledDisk.parametrize]
        calc ‖(e_ch j).1.center + (e_ch j).1.radius • x‖
            ≤ ‖(e_ch j).1.center‖ + ‖(e_ch j).1.radius • x‖ := norm_add_le _ _
          _ = ‖(e_ch j).1.center‖ + (e_ch j).1.radius := by
              rw [norm_smul, Real.norm_of_nonneg (e_ch j).1.radius_pos.le, mem_unitCircleSet.mp hx_u, mul_one]
          _ < 1 - η := by linarith [hη_sites (e_ch j).1 (e_ch j).2, (e_ch j).1.radius_pos]
      linarith
  -- Construct `S_ext` via `replaceOuterBase`!
  let S_ext : SmoothModelSurfaceStage4D b_ch :=
    S_ch.replaceOuterBase (b' := b_ch) F_new W_new hWnew_o hF_cd hF_bij hBase_sub hF_inj hF_eq_in hF_b' hF_K hF_disj_tor
  have hSext_tube : S_ext.toThickened.thickening ⊆
      Φ '' (r_ch.chart '' (r_ch.sites.surface ×ˢ closedBall (0 : ℂ) (4 * ρ_tor))) := by
    intro y hy
    rw [S_ext.thickening_eq] at hy
    rcases hy with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hyT
    · obtain ⟨q, hq_pd, hq_n, hEq, _, _⟩ := hFnew_base_chart p hp
      change F_new (handleToEuc4 p) ∈ _
      rw [hEq]
      exact mem_image_of_mem Φ (mem_image_of_mem r_ch.chart
        ⟨r_ch.sites.plane_mem_surface hq_pd, mem_closedBall_zero_iff.mpr (by change ‖q.2‖ ≤ 4 * ρ_tor; linarith)⟩)
    · rcases mem_iUnion.mp hyT with ⟨j, z, hz, rfl⟩
      change S_ch.torusMap j z ∈ _
      rw [hSch_tor j z]
      obtain ⟨hpt, hwn⟩ := htor_norm j z hz
      exact mem_image_of_mem Φ (mem_image_of_mem r_ch.chart
        ⟨r_ch.sites.torus_mem_surface (e_ch j).2 _ hpt,
          mem_closedBall_zero_iff.mpr (by change ‖(p1bStep3_oaiTorusPinchedMapSigned _ _ _ z).2‖ ≤ 4 * ρ_tor; linarith [hwn, hρ0])⟩)
  have hSext_W : S_ext.toThickened.thickening ⊆ Φ '' W := by
    refine hSext_tube.trans ?_
    rintro _ ⟨_, ⟨⟨a, w⟩, ⟨ha, hw⟩, rfl⟩, rfl⟩
    exact mem_image_of_mem Φ (htube_sub ⟨hU_sub ha,
      mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw, hρ_tube])⟩).2
  -- Exact collar match on `1 - δ_col / 4 ≤ ‖p.1‖ ≤ 1`:
  have hSext_collar : ∀ p : StandardHandle, 1 - δ_col / 4 ≤ ‖(p.1 : Euc2)‖ →
      S_ext.baseMap (handleToEuc4 p) =
        Φ (r_par.chart (Prod.map (r_par.sites.torusInclusion p_j.1) id
          (p1bStep3_oaiTorusPinchedMapSigned lam ρ_tor sgn_par
            (extBasisModel4D side (collarLinMap Λ (handleToEuc4 p)))))) := by
    intro p hge
    have hF : S_ext.baseMap (handleToEuc4 p) = F_right (handleToEuc4 p) := by
      change F_new (handleToEuc4 p) = _; dsimp only [F_new]
      rw [ite_eq_right (by simp [handleToEuc4]; dsimp [δ_col] at hge; linarith)]
    have hsc_id : fplus_scaleV δ_s (handleToEuc4 p) = handleToEuc4 p :=
      fplus_scaleV_eq_id_of_ge hδs0 (by simp [handleToEuc4]; dsimp [δ_col] at hge; linarith)
    rw [hF]; dsimp only [F_right]; rw [hsc_id]
    have hqV := (hq_in_Vatt (handleToEuc4 p) (by simp [handleToEuc4]; dsimp [δ_col] at hge; linarith)
      (by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.1.2, hδc0])
      (by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.2.2])).1
    rw [hsc_id] at hqV
    have hgerm_at := hVg_eq _ (hVg'_sub hqV.1)
    rw [hgerm_at]
    have hEq_tor := p1bStep3A_oaiTorusPinchedMapSigned_extBasis_eq hη0 (by linarith) hδc0 hδc_η (by linarith)
      hρ0 hρ_pi hΛ0 hΛ2 hsgn_par side (z := handleToEuc4 p)
      (by simpa [handleToEuc4] using hge) (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
      (by simpa [handleToEuc4] using (fplus_euc2_abs_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2))
      (by simpa [handleToEuc4] using (fplus_euc2_abs_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2))
    dsimp only at hEq_tor
    have hone : ((1 : unitCircle) : ℂ) = 1 := rfl
    change Φ (r_par.chart (r_par.sites.outletChart p_j.1 (if side then .second else .first) 1 _)) = _
    simp only [HandleSites.outletChart, Function.comp_apply, rotateNormal, Pi.one_apply, planeRotation,
      ContinuousLinearMap.mul_apply', hone, one_mul, Prod.mk.eta]
    rw [← hEq_tor]
  -- Exact zero-section membership `S_ext.baseMap (p.1, 0) ∈ Φ '' r_ch.image` on `1 - δ_col / 4 ≤ ‖p.1‖`:
  have hSext_zero_img : ∀ p : StandardHandle, 1 - δ_col / 4 ≤ ‖(p.1 : Euc2)‖ →
      S_ext.baseMap (euc2ProdToEuc4 (p.1.1, 0)) ∈ Φ '' r_ch.image := by
    intro p hge
    let p0 : StandardHandle := (p.1, ⟨0, by simp⟩)
    have hF : S_ext.baseMap (euc2ProdToEuc4 (p.1.1, 0)) = F_right (handleToEuc4 p0) := by
      change F_new (handleToEuc4 p0) = _; dsimp only [F_new]
      rw [ite_eq_right (by simp [handleToEuc4, p0]; dsimp [δ_col] at hge; linarith)]
    rw [hF]; dsimp only [F_right]; rw [r_ch.attachingBoundary_eq]
    set q0 := p1bStep3A_extPolarCollarMap η δ_col ρ_tor Λ sgn_ch (TW (fplus_scaleV δ_s (handleToEuc4 p0)))
    obtain ⟨_, _, _, hq0_pd_fn⟩ := hq_in_Vatt (handleToEuc4 p0)
      (by simp [handleToEuc4, p0]; dsimp [δ_col] at hge; linarith)
      (by simp [handleToEuc4, p0]; linarith [mem_closedBall_zero_iff.mp p.1.2, hδc0])
      (by simp [handleToEuc4, p0]; norm_num)
    obtain ⟨hq0_pd, _⟩ := hq0_pd_fn (by simpa [handleToEuc4, p0] using mem_closedBall_zero_iff.mp p.1.2)
    have hq0_2 : q0.2 = 0 := by
      apply Complex.ext
      · rw [fplus_extPolarCollarMap_re, hTW_snd, fplus_scaleV_snd]; simp [handleToEuc4, p0]
      · exact (p1bStep3A_extPolarCollarMap_im_eq_zero_iff hη0 hδc0 hρ0 hΛ0 hΛ2 hsgn_ch
          (by rw [hTW_norm, fplus_scaleV_fst]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, p0]; linarith [mem_closedBall_zero_iff.mp p.1.2])
          (by rw [hTW_snd, fplus_scaleV_snd]; simp [handleToEuc4, p0]; norm_num)).mpr
          (by rw [hTW_snd, fplus_scaleV_snd]; simp [handleToEuc4, p0])
    refine mem_image_of_mem Φ ⟨r_ch.sites.planeInclusion q0.1, r_ch.sites.plane_mem_surface hq0_pd, ?_⟩
    change r_ch.chart (r_ch.sites.planeInclusion q0.1, 0) = r_ch.chart (r_ch.sites.planeInclusion q0.1, q0.2)
    rw [hq0_2]
  -- Nonzero-shift avoidance (both full `w.im = 0` slice and `rotNegPiDivTwo` vs `Φ '' r_ch.image`!):
  refine ⟨δ_col, S_ext, rfl, hδc0, by dsimp [δ_col]; linarith, hδc16, fun j => ⟨rfl, rfl, rfl⟩,
    hSext_W, hSext_tube, hSext_collar, hSext_zero_img, ?_⟩
  intro α ρ_s hα0 hα200 hρs0 hρs hρs32
  have hα16 : |α| ≤ 1 / 16 := hα200.trans (by norm_num)
  have hsub_zeroIm : Disjoint (S_ext.subStage hα200 hρs0 hρs32).toThickened.thickening
      (Φ '' (r_ch.chart '' {x : r_ch.sites.ambientSurface × ℂ |
        x.1 ∈ r_ch.sites.surface ∧ ‖x.2‖ < ρ_tube ∧ x.2.im = 0})) := by
    rw [Set.disjoint_left]
    rintro y hyS ⟨_, ⟨⟨a, w⟩, ⟨haS, hw_lt, hw_im⟩, rfl⟩, hEq⟩
    have hm_aw : (a, w) ∈ e_r.source ∩ r_ch.chart ⁻¹' W := htube_sub ⟨hU_sub haS, mem_ball_zero_iff.mpr hw_lt⟩
    rw [(S_ext.subStage hα200 hρs0 hρs32).thickening_eq] at hyS
    rcases hyS with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hyT
    · let v' : ClosedD2 := ⟨normalStripBlendMap α ρ_s p.1.1 p.2.1,
        mem_closedBall_zero_iff.mpr (normalStripBlendMap_maps_closedD2 hα16 hρs0 hρs32 (mem_closedBall_zero_iff.mp p.2.2))⟩
      have hp' : (p.1, v') ∈ puncturedDiscBase S_ch.toThickened.genus S_ch.genus_pos := hp
      obtain ⟨q, hq_pd, hq_n, hbase_eq, _, hq_im_iff⟩ := hFnew_base_chart (p.1, v') hp'
      have harg : baseStripMap4D α ρ_s (handleToEuc4 p) = handleToEuc4 (p.1, v') := by
        simp [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v']
      change Φ (r_ch.chart (a, w)) = F_new (baseStripMap4D α ρ_s (handleToEuc4 p)) at hEq
      rw [harg, hbase_eq] at hEq
      have hm_q : r_ch.sites.thickenedBase q ∈ e_r.source ∩ r_ch.chart ⁻¹' W :=
        htube_sub ⟨hU_sub (r_ch.sites.plane_mem_surface hq_pd), mem_ball_zero_iff.mpr (by change ‖q.2‖ < ρ_tube; linarith)⟩
      have hpair := e_r.injOn hm_q.1 hm_aw.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hΦ_inj hm_q.2 hm_aw.2 hEq.symm)
      have hv1_zero : v'.1 1 = 0 := hq_im_iff.mp ((congrArg (fun x : r_ch.sites.ambientSurface × ℂ => x.2.im) hpair).trans hw_im)
      exact (p1bStep3A_normalStrip_snd_ne_zero hα0 hα16 hρs0 hρs (mem_closedBall_zero_iff.mp p.2.2)).2 hv1_zero
    · rcases mem_iUnion.mp hyT with ⟨j, z, hz, rfl⟩
      have hz_mem : torusStripMap α ρ_s z ∈ modelPuncturedTorus4D :=
        torusStripMap_maps_modelPuncturedTorus4D hα16 hρs0 hρs32 ⟨z, hz, rfl⟩
      let pinched := p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * (ρ_tor / 8)) (ρ_tor / 8) sgn_ch
      obtain ⟨hpt, hwn⟩ := htor_norm j (torusStripMap α ρ_s z) hz_mem
      change Φ (r_ch.chart (a, w)) = S_ch.torusMap j (torusStripMap α ρ_s z) at hEq
      rw [hSch_tor j _] at hEq
      have hm_t : Prod.map (r_ch.sites.torusInclusion (e_ch j).1) id (pinched (torusStripMap α ρ_s z)) ∈
          e_r.source ∩ r_ch.chart ⁻¹' W :=
        htube_sub ⟨hU_sub (r_ch.sites.torus_mem_surface (e_ch j).2 _ hpt),
          mem_ball_zero_iff.mpr (by change ‖(pinched (torusStripMap α ρ_s z)).2‖ < ρ_tube; linarith)⟩
      have hpair := e_r.injOn hm_t.1 hm_aw.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hΦ_inj hm_t.2 hm_aw.2 hEq.symm)
      have him0 : (pinched (torusStripMap α ρ_s z)).2.im = 0 :=
        (congrArg (fun x : r_ch.sites.ambientSurface × ℂ => x.2.im) hpair).trans hw_im
      have him_eq : (pinched (torusStripMap α ρ_s z)).2.im = sgn_ch * ((ρ_tor / 8) * (torusThickInvV (torusStripMap α ρ_s z)) 1) := by
        simp [pinched, p1bStep3_oaiTorusPinchedMapSigned, p1bStep3_oaiTorusPinchedMap, p1bStep3_normalSign, euc2ToComplex_A9]
      rw [him_eq] at him0
      have hv_s1_zero : (torusThickInvV (torusStripMap α ρ_s z)) 1 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp him0).resolve_left hsgn_ch_ne)).resolve_left (by positivity)
      rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, -, rfl⟩
      have hθ1 : ‖(θ : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
      have hφ1 : ‖(φ : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
      have hv1 : ‖(v : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
      have hinv0 := torusThickMap_wide_inv_ext hθ1 hφ1 (hv1.trans_lt (by norm_num))
      have hvs_eq : torusThickInvV (torusStripMap α ρ_s (torusThickMap θ.1 φ.1 v.1)) = normalStripMap α ρ_s v.1 := by
        dsimp only [torusStripMap]; rw [hinv0.2.1, hinv0.2.2.1, hinv0.2.2.2]
        exact (torusThickMap_wide_inv_ext ((norm_circlePinchMap _ _).trans hθ1) ((norm_circlePinchMap _ _).trans hφ1)
          ((normalStripMap_maps_closedD2 hα16 hρs0 hρs32 hv1).trans_lt (by norm_num))).2.2.2
      rw [hvs_eq] at hv_s1_zero
      exact (p1bStep3A_normalStrip_snd_ne_zero hα0 hα16 hρs0 hρs hv1 (u := 0)).1 hv_s1_zero
  have hsub_img : Disjoint (S_ext.subStage hα200 hρs0 hρs32).toThickened.thickening (Φ '' r_ch.image) :=
    hsub_zeroIm.mono_right (by rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨r_ch.chart (a, 0), ⟨(a, 0), ⟨ha, by simp [hρtube_pos], rfl⟩, rfl⟩, rfl⟩)
  refine ⟨hsub_zeroIm, hsub_img, ?_⟩
  rw [Set.disjoint_left]
  rintro y hyS ⟨_, ⟨a, ha, rfl⟩, hEq⟩
  have hm_a0 : (a, (0 : ℂ)) ∈ e_r.source ∩ r_ch.chart ⁻¹' W :=
    htube_sub ⟨hU_sub ha, mem_ball_zero_iff.mpr (by rw [norm_zero]; exact hρtube_pos)⟩
  rw [(S_ext.rotNegPiDivTwo.subStage hα200 hρs0 hρs32).thickening_eq] at hyS
  rcases hyS with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hyT
  · let v_strip : Euc2 := normalStripBlendMap α ρ_s p.1.1 p.2.1
    have hv_strip_ne : v_strip ≠ 0 := fun h0 =>
      (p1bStep3A_normalStrip_snd_ne_zero hα0 hα16 hρs0 hρs (mem_closedBall_zero_iff.mp p.2.2)).2
        (by rw [show normalStripBlendMap α ρ_s p.1.1 p.2.1 = v_strip from rfl, h0]; simp)
    let v_rot_val : Euc2 := (euc4ToEuc2Prod (collarRotMap (-(Real.pi / 2)) (euc2ProdToEuc4 (p.1.1, v_strip)))).2
    have hv_rot_norm : ‖v_rot_val‖ = ‖v_strip‖ := by dsimp [v_rot_val, collarRotMap]; simp [norm_rotAngle2D]
    let v' : ClosedD2 := ⟨v_rot_val, mem_closedBall_zero_iff.mpr (hv_rot_norm ▸
      normalStripBlendMap_maps_closedD2 hα16 hρs0 hρs32 (mem_closedBall_zero_iff.mp p.2.2))⟩
    have hp' : (p.1, v') ∈ puncturedDiscBase S_ch.toThickened.genus S_ch.genus_pos := hp
    obtain ⟨q, hq_pd, hq_n, hbase_eq, hq_re, hq_im_iff⟩ := hFnew_base_chart (p.1, v') hp'
    have harg : collarRotMap (-(Real.pi / 2)) (baseStripMap4D α ρ_s (handleToEuc4 p)) = handleToEuc4 (p.1, v') := by
      simp [baseStripMap4D, collarRotMap, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v', v_rot_val, v_strip]
    change Φ (r_ch.parametrization a) = F_new (collarRotMap (-(Real.pi / 2)) (baseStripMap4D α ρ_s (handleToEuc4 p))) at hEq
    rw [harg, hbase_eq] at hEq
    have hm_q : r_ch.sites.thickenedBase q ∈ e_r.source ∩ r_ch.chart ⁻¹' W :=
      htube_sub ⟨hU_sub (r_ch.sites.plane_mem_surface hq_pd), mem_ball_zero_iff.mpr (by change ‖q.2‖ < ρ_tube; linarith)⟩
    have hpair := e_r.injOn hm_q.1 hm_a0.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hΦ_inj hm_q.2 hm_a0.2 hEq.symm)
    have hq2_zero : q.2 = 0 := congrArg Prod.snd hpair
    have hv1_zero : v'.1 1 = 0 := hq_im_iff.mp (by rw [hq2_zero]; rfl)
    have hσ_pos : 0 < fplus_scaleSigma δ_s ‖(p.1 : Euc2)‖ := by linarith [(fplus_scaleSigma_bounds δ_s ‖(p.1 : Euc2)‖).1]
    have hv0_zero : v'.1 0 = 0 := by
      have h0 : (ρ_tor / 8) * (fplus_scaleSigma δ_s ‖(p.1 : Euc2)‖ * v'.1 0) = 0 := by
        rw [← hq_re, hq2_zero]; rfl
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by positivity))).resolve_left hσ_pos.ne'
    have hv'_zero : v'.1 = 0 := by ext i; fin_cases i <;> assumption
    have hnorm0 : ‖v_strip‖ = 0 := by rw [← hv_rot_norm]; change ‖v'.1‖ = 0; rw [hv'_zero, norm_zero]
    exact hv_strip_ne (norm_eq_zero.mp hnorm0)
  · have hsub : (S_ext.rotNegPiDivTwo.subStage hα200 hρs0 hρs32).torusMap =
        (S_ext.subStage hα200 hρs0 hρs32).torusMap := rfl
    exact Set.disjoint_left.mp hsub_img
      (by rw [(S_ext.subStage hα200 hρs0 hρs32).thickening_eq]; exact Or.inr (hsub ▸ hyT))
      (by rw [← hEq]; exact mem_image_of_mem Φ ⟨a, ha, rfl⟩)

end StageOuterCollarUpgrade

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fplus_torusSwapAB4D_extBasis
#print axioms Poincare4DModern.Core.fplus_extPolarCollarMap_props_anyDelta
#print axioms Poincare4DModern.Core.fplus_oaiStage_upgrade_extCollar
