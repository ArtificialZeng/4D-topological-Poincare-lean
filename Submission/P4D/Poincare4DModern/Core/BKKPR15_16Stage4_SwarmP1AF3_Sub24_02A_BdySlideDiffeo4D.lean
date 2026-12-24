import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_01A_ChartPushAndNeckSep4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_01_OutwardCapsAndProbe4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Module 02A: Compactly-Supported `b_B`-Avoiding Angular Slide Diffeomorphism
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_02A_BdySlideDiffeo4D`)

Resolves the `b_B m` crossing obstruction for contraction spheres `S_m` (board #26 / #43):
constant `v0Scale1 δ` (`0 < δ < 1/512`) separates `exactNeckAndSlab m` from itself, yet pushes
`exactNeck m ∩ {r₂ ∈ [503/512, 8081/8192]}` across the attaching boundary 3-manifold
`b_B m = swarmModelMeridianB.framing '' attachingRegion`.

We construct a clean, explicit, compactly-supported `C^∞` diffeomorphism
`sub24AngSlideDiffeo ε η : SmoothEucDiffeo 4` (for arbitrary `0 < ε ≤ 1/16`, `0 < η ≤ 1/256`)
that:
1. Preserves `‖euc4FstCLM z‖` and `‖euc4SndCLM z‖` **identically** on all of `Euc4`!
2. Acts only inside an `O(ε, η)`-neighborhood of the compact model subset
   `sub24_Ksup_model ⊆ swarmModelStage.toThickened.thickening ∪ v0ModelOuterSlab`, and equals `id`
   outside `ball 0 3`, on `‖euc4SndCLM z‖ = 1`, on `‖euc4SndCLM z‖ < 63/128`, and on all of
   `DiffTop.ModelWhitneyQuarter` (`z 1 = 0`).
3. Maps every point of `v0ModelExactNeck ∪ outerSlab(swarmContractionOffset s)` out of
   `swarmModelMeridianB.framing '' attachingRegion` (`b_B m`), by strictly stretching the first-factor
   angle `arg(z₁)` around `c₀ = swarmShiftAngle 0 = 1/16` so that `|arg(z₁) - 1/16| ≥ sub24_shiftDev (1/16)`
   is sent strictly outside `[-sub24_shiftDev (1/8), sub24_shiftDev (1/8)]`!
4. Lifts via `SwarmV5.exists_smoothDiffeo4D_of_compact_supported` to a global `SmoothDiffeo4D M`
   `sub24ChartAngSlide C hR ε η` that fixes any closed obstacle `Z` disjoint from
   `C.scaledEmbed '' sub24_Ksup_model` pointwise for sufficiently small `(ε, η)`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators Classical

/-! ## Section 1: Exact Angular & Radial Bounds for `b_A`, `b_B`, `exactNeck`, and `K_sup` -/

section Sub24AngleAndBdyBounds

/-- Odd angular deviation `swarmShiftAngle x - 1/16 = x - (7/8) sin x`. -/
def sub24_shiftDev (x : ℝ) : ℝ :=
  swarmShiftAngle x - 1 / 16

lemma sub24_shiftDev_eq (x : ℝ) : sub24_shiftDev x = x - (7 / 8 : ℝ) * Real.sin x := by
  unfold sub24_shiftDev swarmShiftAngle; ring

lemma sub24_shiftDev_zero : sub24_shiftDev 0 = 0 := by
  simp [sub24_shiftDev_eq]

lemma sub24_shiftDev_neg (x : ℝ) : sub24_shiftDev (-x) = -sub24_shiftDev x := by
  simp only [sub24_shiftDev_eq, Real.sin_neg]; ring

lemma sub24_shiftDev_strictMono : StrictMono sub24_shiftDev := by
  intro a b hab
  have h := strictMono_swarmShiftAngle hab
  unfold sub24_shiftDev; linarith

lemma sub24_shiftDev_abs (x : ℝ) : |sub24_shiftDev x| = sub24_shiftDev |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg]
    simpa [sub24_shiftDev_zero] using sub24_shiftDev_strictMono.monotone hx
  · rw [abs_of_nonpos hx, abs_of_nonpos]
    · rw [sub24_shiftDev_neg]
    · simpa [sub24_shiftDev_zero] using sub24_shiftDev_strictMono.monotone hx

lemma sub24_shiftDev_bounds :
    (1 / 128 : ℝ) < sub24_shiftDev (1 / 16) ∧
    (1 / 64 : ℝ) < sub24_shiftDev (1 / 8) ∧
    sub24_shiftDev (1 / 8) < 1 / 32 ∧
    sub24_shiftDev (1 / 16) < sub24_shiftDev (1 / 8) := by
  have hs16 : Real.sin (1 / 16) < 1 / 16 := Real.sin_lt (by norm_num)
  have hs8_lt : Real.sin (1 / 8) < 1 / 8 := Real.sin_lt (by norm_num)
  have hs8_gt : (1 / 8 : ℝ) - (1 / 8 : ℝ) ^ 3 / 6 < Real.sin (1 / 8) :=
    Real.sin_gt_sub_cube (by norm_num)
  refine ⟨?_, ?_, ?_, sub24_shiftDev_strictMono (by norm_num)⟩
  · rw [sub24_shiftDev_eq]; linarith
  · rw [sub24_shiftDev_eq]; linarith
  · rw [sub24_shiftDev_eq]; linarith

lemma sub24_shiftDev_eps_bounds {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 16) :
    sub24_shiftDev (1 / 8) < sub24_shiftDev ((1 + ε) / 8) ∧
    sub24_shiftDev ((1 + ε) / 8) < 3 / 64 := by
  have h1 : sub24_shiftDev (1 / 8) < sub24_shiftDev ((1 + ε) / 8) :=
    sub24_shiftDev_strictMono (by linarith)
  have h2 : sub24_shiftDev ((1 + ε) / 8) ≤ sub24_shiftDev (17 / 128) :=
    sub24_shiftDev_strictMono.monotone (by linarith)
  have hs : (17 / 128 : ℝ) - (17 / 128 : ℝ) ^ 3 / 6 < Real.sin (17 / 128) :=
    Real.sin_gt_sub_cube (by norm_num)
  have h3 : sub24_shiftDev (17 / 128) < 3 / 64 := by
    rw [sub24_shiftDev_eq]; norm_num at hs ⊢; linarith
  exact ⟨h1, lt_of_le_of_lt h2 h3⟩

/-- Polar angle extraction for `r • rotAngle2D θ torusBaseE0` with `r > 0` and `θ ∈ (0, π/4)`. -/
lemma sub24_rotBase_firstQuad_arctan {r θ : ℝ} (hr : 0 < r) (hθ0 : 0 < θ) (hθ1 : θ < 1 / 4) :
    let v : Euc 2 := r • rotAngle2D θ torusBaseE0
    0 < v 0 ∧ 0 < v 1 ∧ v 1 < v 0 ∧ Real.arctan (v 1 / v 0) = θ := by
  intro v
  have hv0 : v 0 = r * Real.cos θ := by
    simp [v, rotAngle2D, torusBaseE0]
  have hv1 : v 1 = r * Real.sin θ := by
    simp [v, rotAngle2D, torusBaseE0]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hsin_lt_cos : Real.sin θ < Real.cos θ := by
    have h1 : Real.sin θ < θ := Real.sin_lt hθ0
    have h2 : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
    nlinarith
  have h0 : 0 < v 0 := by rw [hv0]; exact mul_pos hr hcos
  have h1 : 0 < v 1 := by rw [hv1]; exact mul_pos hr hsin
  have hlt : v 1 < v 0 := by rw [hv0, hv1]; exact mul_lt_mul_of_pos_left hsin_lt_cos hr
  have harc : Real.arctan (v 1 / v 0) = θ := by
    rw [hv0, hv1, mul_div_mul_left _ _ hr.ne', ← Real.tan_eq_sin_div_cos]
    exact Real.arctan_tan (by linarith) (by linarith)
  exact ⟨h0, h1, hlt, harc⟩

/-- Exact norm and angle bounds on `b_B = swarmModelMeridianB.framing '' attachingRegion`. -/
lemma sub24_meridianB_bdy_bounds (p : attachingRegion) :
    let z := swarmModelMeridianB.framing p.1
    503 / 512 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 8081 / 8192 ∧
    503 / 512 ≤ ‖euc4SndCLM z‖ ∧ ‖euc4SndCLM z‖ ≤ 8081 / 8192 ∧
    0 < z 0 ∧ 0 < z 1 ∧ z 1 < z 0 ∧
    |Real.arctan (z 1 / z 0) - 1 / 16| ≤ sub24_shiftDev (1 / 8) := by
  intro z
  have hu1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hw_le : ‖(p.1.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
  have hw0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) (0 : Fin 2)).trans hw_le
  have hw1 : |(p.1.2 : Euc 2) 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) (1 : Fin 2)).trans hw_le
  set t1 : ℝ := (p.1.2 : Euc 2) 1 / 8
  set t0 : ℝ := (p.1.2 : Euc 2) 0 / 8
  have ht1 : |t1| ≤ 1 / 8 := by
    dsimp only [t1]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have ht0 : |t0| ≤ 1 / 8 := by
    dsimp only [t0]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hcos_le : Real.cos t1 ≤ 1 := Real.cos_le_one t1
  have hcos_ge : 127 / 128 ≤ Real.cos t1 := by
    have h := Real.one_sub_sq_div_two_le_cos (x := t1)
    have hsq : t1 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t1]
    linarith
  have hsin_abs : |Real.sin t1| ≤ 1 / 8 := (Real.abs_sin_le_abs).trans ht1
  have hsin_b := abs_le.mp hsin_abs
  set r1 : ℝ := 1 - (Real.cos t1 + Real.sin t1) / 64
  set r2 : ℝ := 1 - (Real.cos t1 - Real.sin t1) / 64
  have hr1_lo : 503 / 512 ≤ r1 := by dsimp only [r1]; linarith
  have hr1_hi : r1 ≤ 8081 / 8192 := by dsimp only [r1]; linarith
  have hr2_lo : 503 / 512 ≤ r2 := by dsimp only [r2]; linarith
  have hr2_hi : r2 ≤ 8081 / 8192 := by dsimp only [r2]; linarith
  have hfst : euc4FstCLM z = r1 • rotAngle2D (swarmShiftAngle t0) torusBaseE0 := by
    change euc4FstCLM (swarmMeridianBExt (handleToEuc4 p.1)) = _
    unfold swarmMeridianBExt
    simp [handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, r1, t0, t1]
  have hsnd : euc4SndCLM z = r2 • swarmDiskShift2D (-(p.1.1 : Euc 2)) := by
    change euc4SndCLM (swarmMeridianBExt (handleToEuc4 p.1)) = _
    unfold swarmMeridianBExt
    simp [handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, r2, t1]
  have hfst_n : ‖euc4FstCLM z‖ = r1 := by
    rw [hfst, norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_torusBaseE0, mul_one]
  have hsnd_n : ‖euc4SndCLM z‖ = r2 := by
    rw [hsnd, norm_smul, Real.norm_of_nonneg (by linarith), norm_swarmDiskShift2D, norm_neg, hu1, mul_one]
  have hdev : |swarmShiftAngle t0 - 1 / 16| ≤ sub24_shiftDev (1 / 8) := by
    change |sub24_shiftDev t0| ≤ _
    rw [sub24_shiftDev_abs]
    exact sub24_shiftDev_strictMono.monotone ht0
  have hdev_b := abs_le.mp hdev
  have hsb := sub24_shiftDev_bounds
  have hθ0 : 0 < swarmShiftAngle t0 := by linarith
  have hθ1 : swarmShiftAngle t0 < 1 / 4 := by linarith
  have hq := sub24_rotBase_firstQuad_arctan (by linarith : 0 < r1) hθ0 hθ1
  have hz0 : z 0 = (r1 • rotAngle2D (swarmShiftAngle t0) torusBaseE0) 0 := by
    have := congrArg (fun v : Euc 2 => v 0) hfst
    simpa [euc4FstCLM, euc4ToEuc2Prod] using this
  have hz1 : z 1 = (r1 • rotAngle2D (swarmShiftAngle t0) torusBaseE0) 1 := by
    have := congrArg (fun v : Euc 2 => v 1) hfst
    simpa [euc4FstCLM, euc4ToEuc2Prod] using this
  rw [hfst_n, hsnd_n, hz0, hz1]
  refine ⟨hr1_lo, hr1_hi, hr2_lo, hr2_hi, hq.1, hq.2.1, hq.2.2.1, ?_⟩
  rw [hq.2.2.2]; exact hdev

/-- Every point of `b_A = swarmModelMeridianA.framing '' attachingRegion` has `‖euc4SndCLM z‖ > 1`. -/
lemma sub24_meridianA_bdy_snd_gt_one (p : attachingRegion) :
    1 < ‖euc4SndCLM (swarmModelMeridianA.framing p.1)‖ := by
  have hw_le : ‖(p.1.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
  have hw1 : |(p.1.2 : Euc 2) 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) (1 : Fin 2)).trans hw_le
  set t1 : ℝ := (p.1.2 : Euc 2) 1 / 8
  have ht1 : |t1| ≤ 1 / 8 := by
    dsimp only [t1]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hcos_ge : 127 / 128 ≤ Real.cos t1 := by
    have h := Real.one_sub_sq_div_two_le_cos (x := t1)
    have hsq : t1 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t1]
    linarith
  have hsin_b := abs_le.mp ((Real.abs_sin_le_abs).trans ht1)
  have hsnd : euc4SndCLM (swarmModelMeridianA.framing p.1) =
      (1 + (Real.cos t1 - Real.sin t1) / 64) •
        rotAngle2D (swarmShiftAngle ((p.1.2 : Euc 2) 0 / 8)) torusBaseE0 := by
    change euc4SndCLM (swarmMeridianAExt (handleToEuc4 p.1)) = _
    unfold swarmMeridianAExt
    simp [handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, t1]
  rw [hsnd, norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_torusBaseE0, mul_one]
  linarith

/-- Sharp exponential tail bound: `Real.smoothTransition t < 1 / 1000` for `t ≤ 1 / 64`. -/
lemma sub24_smoothTransition_lt_inv1000 {t : ℝ} (ht : t ≤ 1 / 64) :
    Real.smoothTransition t < 1 / 1000 := by
  by_cases h0 : t ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos h0]; norm_num
  · push Not at h0
    have h1t : 63 / 64 ≤ 1 - t := by linarith
    have h1t_pos : 0 < 1 - t := by linarith
    unfold Real.smoothTransition
    have hfa : expNegInvGlue t = Real.exp (-t⁻¹) := by
      simp [expNegInvGlue, h0.not_ge]
    have hfb : expNegInvGlue (1 - t) = Real.exp (-(1 - t)⁻¹) := by
      simp [expNegInvGlue, h1t_pos.not_ge]
    rw [hfa, hfb]
    have ha_pos : 0 < Real.exp (-t⁻¹) := Real.exp_pos _
    have hb_pos : 0 < Real.exp (-(1 - t)⁻¹) := Real.exp_pos _
    have hden_gt : Real.exp (-(1 - t)⁻¹) < Real.exp (-t⁻¹) + Real.exp (-(1 - t)⁻¹) := by linarith
    have hstep1 : Real.exp (-t⁻¹) / (Real.exp (-t⁻¹) + Real.exp (-(1 - t)⁻¹)) <
        Real.exp (-t⁻¹) / Real.exp (-(1 - t)⁻¹) :=
      div_lt_div_of_pos_left ha_pos hb_pos hden_gt
    have hinv_t : (64 : ℝ) ≤ t⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) h0]; simpa [one_div] using ht
    have hinv_1t : (1 - t)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ h1t_pos (by norm_num)]; linarith
    have hexp_le : Real.exp (-t⁻¹) / Real.exp (-(1 - t)⁻¹) ≤ Real.exp (-62) := by
      rw [← Real.exp_sub]
      exact Real.exp_le_exp.mpr (by linarith)
    have hexp62 : (1000 : ℝ) < Real.exp 62 := by
      have h31 : (32 : ℝ) ≤ Real.exp 31 := by linarith [Real.add_one_le_exp (31 : ℝ)]
      have hsq : Real.exp 62 = Real.exp 31 * Real.exp 31 := by
        rw [← Real.exp_add]; norm_num
      rw [hsq]; nlinarith
    have hexpm62 : Real.exp (-62) < 1 / 1000 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      simpa using hexp62
    linarith

/-- On `v0ModelExactNeck`, whenever `‖euc4SndCLM z‖ ≤ 8081/8192` (the upper `b_B` bound), we have
`‖euc4FstCLM z‖ = 63/64`, `63/64 ≤ ‖euc4SndCLM z‖`, and the first-factor angle `θ = arctan (z 1 / z 0)`
lies in `1/16 ± [sub24_shiftDev (1/16), sub24_shiftDev (1/8)]`. -/
lemma sub24_exactNeck_angle_of_snd_le {u : SphereS2} (hu : u ∈ swarmContractionNeck)
    (hsnd_le : ‖euc4SndCLM (swarmBlendNeckShifted (1 / 16) (u.1, 0))‖ ≤ 8081 / 8192) :
    let z := swarmBlendNeckShifted (1 / 16) (u.1, 0)
    ‖euc4FstCLM z‖ = 63 / 64 ∧
    63 / 64 ≤ ‖euc4SndCLM z‖ ∧
    0 < z 0 ∧ 0 < z 1 ∧ z 1 < z 0 ∧
    sub24_shiftDev (1 / 16) ≤ |Real.arctan (z 1 / z 0) - 1 / 16| ∧
    |Real.arctan (z 1 / z 0) - 1 / 16| ≤ sub24_shiftDev (1 / 8) := by
  intro z
  set s := u.1 2
  obtain ⟨hfst, hfst_n, hsnd_n, hr2_lo, -, -⟩ := v0ModelExactNeck_fst_snd hu
  have hs_abs : |s| ≤ 1 / 2 := hu
  have hs_sq_gt : 235 / 1000 < s ^ 2 := by
    by_contra hle
    push Not at hle
    have hb0 : swarmBeta s = 0 := swarmBeta_eq_zero hle
    have hr2_eq : ‖euc4SndCLM z‖ = 1 := by simpa [z, s, hb0] using hsnd_n
    linarith
  have hr1_eq : swarmR1 s = 63 / 64 := swarmR1_eq_63_64 (by linarith)
  have hfst_n' : ‖euc4FstCLM z‖ = 63 / 64 := by rw [hfst_n, hr1_eq]
  have hsnd_ge : 63 / 64 ≤ ‖euc4SndCLM z‖ := by rw [hsnd_n]; exact hr2_lo
  -- Bound `|s| ≥ 484 / 1000` from `s^2 > 235 / 1000`:
  have hs_abs_ge : 484 / 1000 < |s| := by
    have hsq : (484 / 1000 : ℝ) ^ 2 < |s| ^ 2 := by rw [sq_abs]; norm_num; linarith
    nlinarith [abs_nonneg s]
  -- Define `v_poly = swarmLongAlpha * u_t + (1 - swarmLongAlpha) * u_t^7`
  set t_arg : ℝ := (s + 495 / 1000) / (99 / 100)
  set u_t : ℝ := Real.smoothTransition t_arg
  have hu_t0 : 0 ≤ u_t := Real.smoothTransition.nonneg _
  have hu_t1 : u_t ≤ 1 := Real.smoothTransition.le_one _
  have hα_b : 0 < swarmLongAlpha ∧ swarmLongAlpha < 1 := by
    have hC := swarmLongC_bounds
    unfold swarmLongAlpha; constructor <;> linarith
  set p_val : ℝ := swarmLongAlpha * u_t + (1 - swarmLongAlpha) * u_t ^ 7
  have hp0 : 0 ≤ p_val := by
    dsimp only [p_val]
    have : 0 ≤ u_t ^ 7 := pow_nonneg hu_t0 7
    nlinarith
  have hp1 : p_val ≤ 1 := by
    dsimp only [p_val]
    have : u_t ^ 7 ≤ 1 := pow_le_one₀ hu_t0 hu_t1
    nlinarith
  have hpre_eq : swarmThetaPreLong s = -(1 / 16 : ℝ) - (2 * Real.pi - 1 / 8) * p_val := rfl
  have hsb := sub24_shiftDev_bounds
  -- Split by sign of `s` (either `s < -484/1000` or `s > 484/1000`):
  have hθ_rep : ∃ θ_raw : ℝ,
      euc4FstCLM z = (63 / 64 : ℝ) • rotAngle2D (swarmShiftAngle θ_raw) torusBaseE0 ∧
      1 / 16 ≤ |θ_raw| ∧ |θ_raw| ≤ 1 / 8 := by
    rcases le_or_gt 0 s with hs_nn | hs_neg
    · -- Positive branch: `484/1000 < s ≤ 1/2`, so `1 - t_arg ≤ 1/64`, hence `1 - u_t < 1/1000`
      have hs_gt : 484 / 1000 < s := by rwa [abs_of_nonneg hs_nn] at hs_abs_ge
      have h1mt : 1 - t_arg ≤ 1 / 64 := by dsimp only [t_arg]; linarith
      have h1mu : 1 - u_t < 1 / 1000 := by
        have hsym : Real.smoothTransition (1 - t_arg) = 1 - u_t := by
          unfold u_t Real.smoothTransition
          have hsub : 1 - (1 - t_arg) = t_arg := by ring
          rw [hsub]
          have hd : 0 < expNegInvGlue t_arg + expNegInvGlue (1 - t_arg) := by
            rcases le_or_gt t_arg 0 with ht | ht
            · have : 0 < 1 - t_arg := by linarith
              linarith [expNegInvGlue.nonneg t_arg, expNegInvGlue.pos_of_pos this]
            · linarith [expNegInvGlue.pos_of_pos ht, expNegInvGlue.nonneg (1 - t_arg)]
          have hd' : expNegInvGlue (1 - t_arg) + expNegInvGlue t_arg ≠ 0 := by linarith
          field_simp [hd.ne', hd']; ring
        rw [← hsym]
        exact sub24_smoothTransition_lt_inv1000 h1mt
      have h1mp : 1 - p_val < 1 / 128 := by
        have hu7 : 1 - u_t ^ 7 ≤ 7 * (1 - u_t) := by
          have hfac : 1 - u_t ^ 7 = (1 - u_t) * (1 + u_t + u_t ^ 2 + u_t ^ 3 + u_t ^ 4 + u_t ^ 5 + u_t ^ 6) := by ring
          rw [hfac]
          have hsum : 1 + u_t + u_t ^ 2 + u_t ^ 3 + u_t ^ 4 + u_t ^ 5 + u_t ^ 6 ≤ 7 := by
            have h2 : u_t ^ 2 ≤ 1 := pow_le_one₀ hu_t0 hu_t1
            have h3 : u_t ^ 3 ≤ 1 := pow_le_one₀ hu_t0 hu_t1
            have h4 : u_t ^ 4 ≤ 1 := pow_le_one₀ hu_t0 hu_t1
            have h5 : u_t ^ 5 ≤ 1 := pow_le_one₀ hu_t0 hu_t1
            have h6 : u_t ^ 6 ≤ 1 := pow_le_one₀ hu_t0 hu_t1
            linarith
          nlinarith
        have hrew : 1 - p_val = swarmLongAlpha * (1 - u_t) + (1 - swarmLongAlpha) * (1 - u_t ^ 7) := by
          dsimp only [p_val]; ring
        rw [hrew]; nlinarith
      refine ⟨swarmThetaPreLong s + 2 * Real.pi, ?_, ?_, ?_⟩
      · have hsh : swarmShiftAngle (swarmThetaPreLong s + 2 * Real.pi) =
            swarmShiftAngle (swarmThetaPreLong s) + 2 * Real.pi := by
          unfold swarmShiftAngle; rw [Real.sin_add_two_pi]; ring
        have hrot2pi : rotAngle2D (swarmShiftAngle (swarmThetaPreLong s) + 2 * Real.pi) torusBaseE0 =
            rotAngle2D (swarmShiftAngle (swarmThetaPreLong s)) torusBaseE0 := by
          ext i; fin_cases i <;>
            simp [rotAngle2D, torusBaseE0, Real.cos_add_two_pi, Real.sin_add_two_pi]
        rw [hsh, hrot2pi, ← hr1_eq]; exact hfst
      · have hval : swarmThetaPreLong s + 2 * Real.pi = 1 / 16 + (2 * Real.pi - 1 / 8) * (1 - p_val) := by
          rw [hpre_eq]; ring
        have hge : 1 / 16 ≤ swarmThetaPreLong s + 2 * Real.pi := by
          rw [hval]; nlinarith [Real.pi_gt_three]
        rw [abs_of_nonneg (by linarith)]; exact hge
      · have hval : swarmThetaPreLong s + 2 * Real.pi = 1 / 16 + (2 * Real.pi - 1 / 8) * (1 - p_val) := by
          rw [hpre_eq]; ring
        have hle : swarmThetaPreLong s + 2 * Real.pi ≤ 1 / 8 := by
          rw [hval]; nlinarith [Real.pi_lt_four]
        have hge : 0 ≤ swarmThetaPreLong s + 2 * Real.pi := by
          rw [hval]; nlinarith [Real.pi_gt_three]
        rw [abs_of_nonneg hge]; exact hle
    · -- Negative branch: `-1/2 ≤ s < -484/1000`, so `t_arg ≤ 1/64`, hence `u_t < 1/1000`
      have hs_lt : s < -(484 / 1000) := by
        have := abs_of_neg hs_neg; linarith
      have ht_le : t_arg ≤ 1 / 64 := by dsimp only [t_arg]; linarith
      have hu_lt : u_t < 1 / 1000 := sub24_smoothTransition_lt_inv1000 ht_le
      have hp_lt : p_val < 1 / 128 := by
        have hu7 : u_t ^ 7 ≤ u_t := by
          have h6 : u_t ^ 6 ≤ 1 := pow_le_one₀ hu_t0 hu_t1
          calc u_t ^ 7 = u_t ^ 6 * u_t := by ring
            _ ≤ 1 * u_t := mul_le_mul_of_nonneg_right h6 hu_t0
            _ = u_t := one_mul u_t
        have hpe : p_val ≤ u_t := by
          change swarmLongAlpha * u_t + (1 - swarmLongAlpha) * u_t ^ 7 ≤ u_t
          nlinarith only [hα_b.1, hα_b.2, hu7]
        linarith only [hpe, hu_lt]
      refine ⟨swarmThetaPreLong s, by rw [← hr1_eq]; exact hfst, ?_, ?_⟩
      · have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hle : swarmThetaPreLong s ≤ -(1 / 16 : ℝ) := by
          rw [hpre_eq]; nlinarith only [hp0, hpi3]
        rw [abs_of_nonpos (by linarith only [hle])]; linarith only [hle]
      · have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have hge : -(1 / 8 : ℝ) ≤ swarmThetaPreLong s := by
          rw [hpre_eq]; nlinarith only [hp0, hp_lt, hpi3, hpi4]
        have hle : swarmThetaPreLong s ≤ 0 := by
          rw [hpre_eq]; nlinarith only [hp0, hpi3]
        rw [abs_of_nonpos hle]; linarith only [hge]
  obtain ⟨θ_raw, hfst_raw, hθ_lo, hθ_hi⟩ := hθ_rep
  have hdev_lo : sub24_shiftDev (1 / 16) ≤ |swarmShiftAngle θ_raw - 1 / 16| := by
    change _ ≤ |sub24_shiftDev θ_raw|
    rw [sub24_shiftDev_abs]; exact sub24_shiftDev_strictMono.monotone hθ_lo
  have hdev_hi : |swarmShiftAngle θ_raw - 1 / 16| ≤ sub24_shiftDev (1 / 8) := by
    change |sub24_shiftDev θ_raw| ≤ _
    rw [sub24_shiftDev_abs]; exact sub24_shiftDev_strictMono.monotone hθ_hi
  have hdev_b := abs_le.mp hdev_hi
  have hq := sub24_rotBase_firstQuad_arctan (by norm_num : (0 : ℝ) < 63 / 64)
    (by linarith : 0 < swarmShiftAngle θ_raw) (by linarith : swarmShiftAngle θ_raw < 1 / 4)
  have hz0 : z 0 = ((63 / 64 : ℝ) • rotAngle2D (swarmShiftAngle θ_raw) torusBaseE0) 0 := by
    have := congrArg (fun v : Euc 2 => v 0) hfst_raw
    simpa [euc4FstCLM, euc4ToEuc2Prod] using this
  have hz1 : z 1 = ((63 / 64 : ℝ) • rotAngle2D (swarmShiftAngle θ_raw) torusBaseE0) 1 := by
    have := congrArg (fun v : Euc 2 => v 1) hfst_raw
    simpa [euc4FstCLM, euc4ToEuc2Prod] using this
  rw [hz0, hz1]
  refine ⟨hfst_n', hsnd_ge, hq.1, hq.2.1, hq.2.2.1, ?_, ?_⟩
  · rw [hq.2.2.2]; exact hdev_lo
  · rw [hq.2.2.2]; exact hdev_hi

/-- Compact model core of the angular-slide support:
`r₁ = 63/64`, `r₂ ∈ [503/512, 8081/8192]`, `0 < z 0`, `|arctan (z 1 / z 0) - 1/16| ≤ sub24_shiftDev (1/8)`.
Contained verbatim in `swarmModelStage.toThickened.thickening ∪ v0ModelOuterSlab`. -/
def sub24_Ksup_model : Set Euc4 :=
  {z : Euc4 |
    ‖euc4FstCLM z‖ = 63 / 64 ∧
    503 / 512 ≤ ‖euc4SndCLM z‖ ∧ ‖euc4SndCLM z‖ ≤ 8081 / 8192 ∧
    0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 1 ≤ z 0 ∧
    |Real.arctan (z 1 / z 0) - 1 / 16| ≤ sub24_shiftDev (1 / 8)}

lemma sub24_Ksup_model_z0_pos {z : Euc4} (hz : z ∈ sub24_Ksup_model) : 0 < z 0 := by
  by_contra hle
  have hz0 : z 0 = 0 := le_antisymm (not_lt.mp hle) hz.2.2.2.1
  have hz1 : z 1 = 0 := le_antisymm (hz0 ▸ hz.2.2.2.2.2.1) hz.2.2.2.2.1
  have hsq : ‖euc4FstCLM z‖ ^ 2 = 0 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [euc4FstCLM, euc4ToEuc2Prod, hz0, hz1]
  rw [hz.1] at hsq; norm_num at hsq

lemma sub24_Ksup_model_isCompact : IsCompact sub24_Ksup_model := by
  have hsub : sub24_Ksup_model ⊆ Metric.closedBall (0 : Euc4) 2 := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    have hsq : ‖z‖ ^ 2 ≤ 4 := by
      rw [v0_euc4_norm_sq_split, hz.1]; nlinarith [hz.2.1, hz.2.2.1]
    nlinarith [norm_nonneg z]
  have hcl : IsClosed sub24_Ksup_model := by
    have hbase_cl : IsClosed {z : Euc4 |
        ‖euc4FstCLM z‖ = 63 / 64 ∧ 503 / 512 ≤ ‖euc4SndCLM z‖ ∧ ‖euc4SndCLM z‖ ≤ 8081 / 8192 ∧
        0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 1 ≤ z 0} :=
      (isClosed_eq euc4FstCLM.continuous.norm continuous_const).inter <|
        (isClosed_le continuous_const euc4SndCLM.continuous.norm).inter <|
          (isClosed_le euc4SndCLM.continuous.norm continuous_const).inter <|
            (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter <|
              (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous).inter
                (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
                  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous)
    rw [← isSeqClosed_iff_isClosed]
    intro u x hu hlim
    have hx_base : ‖euc4FstCLM x‖ = 63 / 64 ∧ 503 / 512 ≤ ‖euc4SndCLM x‖ ∧
        ‖euc4SndCLM x‖ ≤ 8081 / 8192 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ x 0 :=
      hbase_cl.isSeqClosed (fun n => ⟨(hu n).1, (hu n).2.1, (hu n).2.2.1, (hu n).2.2.2.1,
        (hu n).2.2.2.2.1, (hu n).2.2.2.2.2.1⟩) hlim
    have hx0_pos : 0 < x 0 := by
      by_contra hle
      have h0 : x 0 = 0 := le_antisymm (not_lt.mp hle) hx_base.2.2.2.1
      have h1 : x 1 = 0 := le_antisymm (h0 ▸ hx_base.2.2.2.2.2) hx_base.2.2.2.2.1
      have hsq : ‖euc4FstCLM x‖ ^ 2 = 0 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc4FstCLM, euc4ToEuc2Prod, h0, h1]
      rw [hx_base.1] at hsq; norm_num at hsq
    have hcont : ContinuousAt (fun z : Euc4 => |Real.arctan (z 1 / z 0) - 1 / 16|) x := by
      have hp0 : ContinuousAt (fun z : Euc4 => z 0) x := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.continuousAt
      have hp1 : ContinuousAt (fun z : Euc4 => z 1) x := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.continuousAt
      exact ((Real.continuous_arctan.continuousAt.comp (hp1.div hp0 hx0_pos.ne')).sub continuousAt_const).abs
    have hle_lim : |Real.arctan (x 1 / x 0) - 1 / 16| ≤ sub24_shiftDev (1 / 8) :=
      le_of_tendsto (hcont.tendsto.comp hlim) (Eventually.of_forall fun n => (hu n).2.2.2.2.2.2)
    exact ⟨hx_base.1, hx_base.2.1, hx_base.2.2.1, hx_base.2.2.2.1, hx_base.2.2.2.2.1,
      hx_base.2.2.2.2.2, hle_lim⟩
  exact (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hcl hsub

lemma sub24_Ksup_model_subset_ball2 : sub24_Ksup_model ⊆ Metric.ball (0 : Euc4) 2 := by
  intro z hz
  rw [mem_ball_zero_iff]
  have hsq : ‖z‖ ^ 2 < 4 := by
    rw [v0_euc4_norm_sq_split, hz.1]; nlinarith [hz.2.1, hz.2.2.1]
  nlinarith [norm_nonneg z]

/-- Every point of `sub24_Ksup_model` lies in `swarmModelStage.toThickened.thickening ∪ v0ModelOuterSlab`. -/
lemma sub24_Ksup_subset_modelBody_union_outerSlab :
    sub24_Ksup_model ⊆ swarmModelStage.toThickened.thickening ∪ v0ModelOuterSlab := by
  intro z hz
  have hz0 : 0 < z 0 := sub24_Ksup_model_z0_pos hz
  set φ1 : ℝ := Real.arctan (z 1 / z 0)
  have hdev : |φ1 - 1 / 16| ≤ sub24_shiftDev (1 / 8) := hz.2.2.2.2.2.2
  -- Solve `swarmShiftAngle t0 = φ1` with `|t0| ≤ 1/8` via IVT:
  have hφ1_mem : φ1 ∈ Set.Icc (swarmShiftAngle (-(1 / 8))) (swarmShiftAngle (1 / 8)) := by
    have hb := abs_le.mp hdev
    have hneg : swarmShiftAngle (-(1 / 8)) = 1 / 16 - sub24_shiftDev (1 / 8) := by
      have := sub24_shiftDev_neg (1 / 8); unfold sub24_shiftDev at this ⊢; linarith
    have hpos : swarmShiftAngle (1 / 8) = 1 / 16 + sub24_shiftDev (1 / 8) := by
      unfold sub24_shiftDev; ring
    exact ⟨by linarith, by linarith⟩
  obtain ⟨t0, ht0_Icc, ht0_eq⟩ := intermediate_value_Icc (by norm_num : -(1 / 8 : ℝ) ≤ 1 / 8)
    contDiff_swarmShiftAngle.continuous.continuousOn hφ1_mem
  have hfst_eq : euc4FstCLM z = (63 / 64 : ℝ) • rotAngle2D (swarmShiftAngle t0) torusBaseE0 := by
    rw [ht0_eq]
    have hcos_pos : 0 < Real.cos φ1 := Real.cos_arctan_pos _
    have htan : Real.tan φ1 = z 1 / z 0 := Real.tan_arctan _
    have hsq_z : z 0 ^ 2 + z 1 ^ 2 = (63 / 64 : ℝ) ^ 2 := by
      have h := hz.1
      have h2 : ‖euc4FstCLM z‖ ^ 2 = (63 / 64 : ℝ) ^ 2 := by rw [h]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
      simpa [euc4FstCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs] using h2
    have hz0_eq : z 0 = (63 / 64 : ℝ) * Real.cos φ1 := by
      have hsin_eq : Real.sin φ1 * z 0 = z 1 * Real.cos φ1 := by
        have h1 : Real.sin φ1 / Real.cos φ1 = z 1 / z 0 := by rw [← Real.tan_eq_sin_div_cos, htan]
        exact (div_eq_div_iff hcos_pos.ne' hz0.ne').mp h1
      have hsq_eq : z 0 ^ 2 = ((63 / 64 : ℝ) * Real.cos φ1) ^ 2 := by
        have hc2 : Real.cos φ1 ^ 2 + Real.sin φ1 ^ 2 = 1 := Real.cos_sq_add_sin_sq φ1
        have hstep : z 0 ^ 2 = (z 0 ^ 2 + z 1 ^ 2) * Real.cos φ1 ^ 2 := by
          calc z 0 ^ 2 = z 0 ^ 2 * (Real.cos φ1 ^ 2 + Real.sin φ1 ^ 2) := by rw [hc2, mul_one]
            _ = z 0 ^ 2 * Real.cos φ1 ^ 2 + (Real.sin φ1 * z 0) ^ 2 := by ring
            _ = z 0 ^ 2 * Real.cos φ1 ^ 2 + (z 1 * Real.cos φ1) ^ 2 := by rw [hsin_eq]
            _ = (z 0 ^ 2 + z 1 ^ 2) * Real.cos φ1 ^ 2 := by ring
        rw [hstep, hsq_z]; ring
      nlinarith
    have hz1_eq : z 1 = (63 / 64 : ℝ) * Real.sin φ1 := by
      have hsin_eq : Real.sin φ1 * z 0 = z 1 * Real.cos φ1 := by
        have h1 : Real.sin φ1 / Real.cos φ1 = z 1 / z 0 := by rw [← Real.tan_eq_sin_div_cos, htan]
        exact (div_eq_div_iff hcos_pos.ne' hz0.ne').mp h1
      rw [hz0_eq] at hsin_eq
      exact mul_right_cancel₀ hcos_pos.ne' (by linarith)
    ext i; fin_cases i
    · simp [euc4FstCLM, euc4ToEuc2Prod, rotAngle2D, torusBaseE0, hz0_eq]
    · simp [euc4FstCLM, euc4ToEuc2Prod, rotAngle2D, torusBaseE0, hz1_eq]
  by_cases hr2 : 63 / 64 ≤ ‖euc4SndCLM z‖
  · -- Upper sub-band (`63/64 ≤ r₂ ≤ 8081/8192 < 1`): directly in `swarmModelStage.toThickened.thickening`!
    left
    have hr2_pos : 0 < ‖euc4SndCLM z‖ := by linarith
    have hr2_le1 : ‖euc4SndCLM z‖ ≤ 1 := hz.2.2.1.trans (by norm_num)
    -- Preimage of `euc4SndCLM z` under `swarmAngleShift2D` (via `swarmDiskShift2D_bijective` on unit sphere!):
    let φ_unit : Euc 2 := ‖euc4SndCLM z‖⁻¹ • euc4SndCLM z
    have hφu_norm : ‖φ_unit‖ = 1 := by
      dsimp only [φ_unit]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr2_pos.le),
        inv_mul_cancel₀ hr2_pos.ne']
    obtain ⟨φ0, hφ0_eq⟩ := swarmDiskShift2D_bijective.2 φ_unit
    have hφ0_norm : ‖φ0‖ = 1 := by
      rw [← norm_swarmDiskShift2D φ0, hφ0_eq, hφu_norm]
    have hφ0_ang : swarmAngleShift2D φ0 = φ_unit := by
      have hds := swarmDiskShift2D_on_sphere hφ0_norm
      rw [← hds, hφ0_eq]
    let θ0 : Euc 2 := rotAngle2D t0 torusBaseE0
    have hθ0_norm : ‖θ0‖ = 1 := by simp [θ0, norm_rotAngle2D, norm_torusBaseE0]
    let z_raw : Euc4 := euc2ProdToEuc4 ((63 / 64 : ℝ) • θ0, ‖euc4SndCLM z‖ • φ0)
    have hmem_raw : z_raw ∈ a4ModelStage.toThickened.thickening := by
      have hmem := mem_a4ModelStage_or_puncture_of_square (r₁ := 63 / 64) (r₂ := ‖euc4SndCLM z‖)
        ⟨le_rfl, by norm_num⟩ ⟨hr2, hr2_le1⟩ hθ0_norm hφ0_norm
      rcases hmem with hst | ⟨q, hq⟩
      · exact hst
      · exfalso
        -- On `a4ModelPuncture`, first coordinate of `z_raw` is negative (`θ_raw 0 > 0 ⟹ θ0 0 < 0`),
        -- contradicting `θ0 0 = cos t0 > 0` for `|t0| ≤ 1/8`!
        have hcos_t0 : 0 < Real.cos t0 :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [ht0_Icc.1, Real.pi_gt_three],
            by linarith [ht0_Icc.2, Real.pi_gt_three]⟩
        have hzraw0_pos : 0 < z_raw 0 := by
          have : z_raw 0 = (63 / 64 : ℝ) * Real.cos t0 := by
            simp [z_raw, θ0, euc2ProdToEuc4, rotAngle2D, torusBaseE0]
          rw [this]; positivity
        have hpunc0_neg : (a4ModelPuncture.framing q) 0 < 0 := by
          have h0 : (a4ModelPunctureExt (handleToEuc4 q)) 0 < 0 := by
            rw [a4ModelPunctureExt_eq_twist q]
            have hq1_le : ‖(q.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2
            have hq10 : |(1 / 64 : ℝ) * (q.1 : Euc 2) 0| ≤ 1 / 64 := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]
              have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q.1 : Euc 2) (0 : Fin 2)).trans hq1_le
              linarith
            have hq2_le : ‖(q.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp q.2.2
            have hv0 : |(q.2 : Euc 2) 0| < 2 :=
              ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q.2 : Euc 2) (0 : Fin 2)).trans hq2_le).trans_lt (by norm_num)
            have hv1 : |(q.2 : Euc 2) 1| < 2 :=
              ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q.2 : Euc 2) (1 : Fin 2)).trans hq2_le).trans_lt (by norm_num)
            have hchord_n : ‖chordS1 ((1 / 64 : ℝ) * (q.1 : Euc 2) 0)‖ = 1 :=
              norm_chordS1 (hq10.trans (by norm_num))
            have hchord_n2 : ‖chordS1 ((1 / 64 : ℝ) * (q.1 : Euc 2) 1)‖ = 1 := by
              have hq11 : |(1 / 64 : ℝ) * (q.1 : Euc 2) 1| ≤ 1 / 64 := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]
                have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q.1 : Euc 2) (1 : Fin 2)).trans hq1_le
                linarith
              exact norm_chordS1 (hq11.trans (by norm_num))
            have htw_eq : a4CliffordTwist (torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (q.1 : Euc 2), (q.2 : Euc 2)))) =
                euc2ProdToEuc4 ((1 + ((q.2 : Euc 2) 0 + (q.2 : Euc 2) 1) / 64) • (-chordS1 ((1 / 64 : ℝ) * (q.1 : Euc 2) 0)),
                  (1 + ((q.2 : Euc 2) 0 - (q.2 : Euc 2) 1) / 64) • (-chordS1 ((1 / 64 : ℝ) * (q.1 : Euc 2) 1))) := by
              unfold torusChordMap
              simp only [euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul]
              exact a4CliffordTwist_torusThickMap hchord_n hchord_n2 hv0 hv1
            rw [htw_eq]
            simp only [euc2ProdToEuc4, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
              Matrix.cons_val_zero, WithLp.ofLp_toLp]
            have hfac_pos : 0 < 1 + ((q.2 : Euc 2) 0 + (q.2 : Euc 2) 1) / 64 := by
              have := abs_le.mp hv0.le; have := abs_le.mp hv1.le; linarith
            have hc_pos : 0 < (chordS1 ((1 / 64 : ℝ) * (q.1 : Euc 2) 0)) 0 := by
              unfold chordS1; simp only [Matrix.cons_val_zero, WithLp.ofLp_toLp]
              have hsq : ((1 / 64 : ℝ) * (q.1 : Euc 2) 0) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
                rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 64 : ℝ) * (q.1 : Euc 2) 0)]
              linarith
            have hneg_c : -(chordS1 ((1 / 64 : ℝ) * (q.1 : Euc 2) 0)) 0 < 0 := by linarith
            exact mul_neg_of_pos_of_neg hfac_pos hneg_c
          exact h0
        have hEq0 := congrArg (fun w : Euc4 => w 0) hq
        change (a4ModelPuncture.framing q) 0 = z_raw 0 at hEq0
        linarith
    refine ⟨z_raw, hmem_raw, ?_⟩
    -- Show `swarmPsiShift z_raw = z`:
    have hpsi_fst : euc4FstCLM (swarmPsiShift z_raw) = euc4FstCLM z := by
      rw [hfst_eq]
      have h1 : euc4FstCLM (swarmPsiShift z_raw) = swarmAngleShift2D ((63 / 64 : ℝ) • θ0) := by
        unfold swarmPsiShift
        simp [z_raw, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [h1, swarmAngleShift2D_smul_rotBase (by norm_num)]
    have hpsi_snd : euc4SndCLM (swarmPsiShift z_raw) = euc4SndCLM z := by
      have h2 : euc4SndCLM (swarmPsiShift z_raw) = swarmAngleShift2D (‖euc4SndCLM z‖ • φ0) := by
        unfold swarmPsiShift
        simp [z_raw, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [h2, swarmAngleShift2D_smul_pos hr2_pos, hφ0_ang]
      dsimp only [φ_unit]; rw [smul_smul, mul_inv_cancel₀ hr2_pos.ne', one_smul]
    calc swarmPsiShift z_raw
        = euc2ProdToEuc4 (euc4FstCLM (swarmPsiShift z_raw), euc4SndCLM (swarmPsiShift z_raw)) :=
          (euc2ProdToEuc4_euc4ToEuc2Prod _).symm
      _ = euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) := by rw [hpsi_fst, hpsi_snd]
      _ = z := euc2ProdToEuc4_euc4ToEuc2Prod z
  · -- Lower sub-band (`503/512 ≤ r₂ < 63/64`): directly in `v0ModelOuterSlab`!
    right
    push Not at hr2
    obtain ⟨u_neg, hu_neg⟩ := swarmDiskShift2D_bijective.2 ((64 / 63 : ℝ) • euc4SndCLM z)
    have hu_norm : ‖-u_neg‖ = (64 / 63 : ℝ) * ‖euc4SndCLM z‖ := by
      rw [norm_neg, ← norm_swarmDiskShift2D u_neg, hu_neg, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 64 / 63)]
    have hu_ge : 1 / 2 ≤ ‖-u_neg‖ := by rw [hu_norm]; linarith [hz.2.1]
    have hu_le : ‖-u_neg‖ ≤ 1 := by rw [hu_norm]; linarith
    let u_d : ClosedD2 := ⟨-u_neg, mem_closedBall_zero_iff.mpr hu_le⟩
    let w_d : ClosedD2 := ⟨WithLp.toLp 2 ![8 * t0, 0], by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖(WithLp.toLp 2 ![8 * t0, 0] : Euc 2)‖ ^ 2 = (8 * t0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
          zero_pow (by norm_num : 2 ≠ 0), add_zero]
      have hle : (8 * t0) ^ 2 ≤ 1 := by nlinarith [ht0_Icc.1, ht0_Icc.2]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![8 * t0, 0] : Euc 2)]⟩
    refine ⟨(u_d, w_d), ⟨hu_ge, by simp [w_d]⟩, ?_⟩
    have hf : euc4FstCLM (swarmModelMeridianB.framing (u_d, w_d)) = euc4FstCLM z := by
      rw [hfst_eq]
      change euc4FstCLM (swarmMeridianBExt (handleToEuc4 (u_d, w_d))) = _
      unfold swarmMeridianBExt
      simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, w_d,
        Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp, zero_div, Real.cos_zero,
        Real.sin_zero, add_zero, show 8 * t0 / 8 = t0 by ring]
      norm_num
    have hs : euc4SndCLM (swarmModelMeridianB.framing (u_d, w_d)) = euc4SndCLM z := by
      have h1 : euc4SndCLM (swarmModelMeridianB.framing (u_d, w_d)) =
          (1 - (Real.cos (0 / 8) - Real.sin (0 / 8)) / 64) • swarmDiskShift2D (-(-u_neg)) := by
        change euc4SndCLM (swarmMeridianBExt (handleToEuc4 (u_d, w_d))) = _
        unfold swarmMeridianBExt
        simp [handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, u_d, w_d]
      rw [h1, zero_div, Real.cos_zero, Real.sin_zero, sub_zero, neg_neg, hu_neg, smul_smul]
      norm_num
    calc swarmModelMeridianB.framing (u_d, w_d)
        = euc2ProdToEuc4 (euc4FstCLM (swarmModelMeridianB.framing (u_d, w_d)),
            euc4SndCLM (swarmModelMeridianB.framing (u_d, w_d))) :=
          (euc2ProdToEuc4_euc4ToEuc2Prod _).symm
      _ = euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) := by rw [hf, hs]
      _ = z := euc2ProdToEuc4_euc4ToEuc2Prod z

end Sub24AngleAndBdyBounds

/-! ## Section 2: Compactly-Supported `C^∞` Angular Contraction & Slide Diffeomorphism -/

section Sub24AngSlideDiffeo

/-- Smooth bump equal to `1` on `[lo, hi]` and `0` outside `(lo - pad, hi + pad)`. -/
def sub24BumpWindow (lo hi pad s : ℝ) : ℝ :=
  Real.smoothTransition ((s - (lo - pad)) / pad) * (1 - Real.smoothTransition ((s - hi) / pad))

lemma contDiff_sub24BumpWindow (lo hi pad : ℝ) :
    ContDiff ℝ ∞ (sub24BumpWindow lo hi pad) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const pad)).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const pad)))

lemma sub24BumpWindow_bounds (lo hi pad s : ℝ) :
    0 ≤ sub24BumpWindow lo hi pad s ∧ sub24BumpWindow lo hi pad s ≤ 1 := by
  unfold sub24BumpWindow
  have h1 := Real.smoothTransition.nonneg ((s - (lo - pad)) / pad)
  have h2 := Real.smoothTransition.le_one ((s - (lo - pad)) / pad)
  have h3 := Real.smoothTransition.nonneg ((s - hi) / pad)
  have h4 := Real.smoothTransition.le_one ((s - hi) / pad)
  exact ⟨mul_nonneg h1 (by linarith), by nlinarith⟩

lemma sub24BumpWindow_eq_one {lo hi pad s : ℝ} (hpad : 0 < pad) (hlo : lo ≤ s) (hhi : s ≤ hi) :
    sub24BumpWindow lo hi pad s = 1 := by
  unfold sub24BumpWindow
  have h1 : 1 ≤ (s - (lo - pad)) / pad := (one_le_div hpad).mpr (by linarith)
  have h2 : (s - hi) / pad ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hpad.le
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.zero_of_nonpos h2]; ring

lemma sub24BumpWindow_eq_zero_of_le {lo hi pad s : ℝ} (hpad : 0 < pad) (hs : s ≤ lo - pad) :
    sub24BumpWindow lo hi pad s = 0 := by
  unfold sub24BumpWindow
  have h1 : (s - (lo - pad)) / pad ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hpad.le
  rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]

lemma sub24BumpWindow_eq_zero_of_ge {lo hi pad s : ℝ} (hpad : 0 < pad) (hs : hi + pad ≤ s) :
    sub24BumpWindow lo hi pad s = 0 := by
  unfold sub24BumpWindow
  have h2 : 1 ≤ (s - hi) / pad := (one_le_div hpad).mpr (by linarith)
  rw [Real.smoothTransition.one_of_one_le h2]; ring

/-- Radial weight `t(z) = β₁(‖z₁‖²) * β₂(‖z₂‖²) ∈ [0, 1]` supported in an `η`-window around
`‖z₁‖ = 63/64`, `‖z₂‖ ∈ [503/512, 8081/8192]`. -/
def sub24RadWeight (η : ℝ) (z : Euc4) : ℝ :=
  sub24BumpWindow ((63 / 64 : ℝ) ^ 2) ((63 / 64 : ℝ) ^ 2) η (‖euc4FstCLM z‖ ^ 2) *
  sub24BumpWindow ((503 / 512 : ℝ) ^ 2) ((8081 / 8192 : ℝ) ^ 2) η (‖euc4SndCLM z‖ ^ 2)

lemma contDiff_sub24RadWeight (η : ℝ) : ContDiff ℝ ∞ (sub24RadWeight η) := by
  have h1 : ContDiff ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖ ^ 2) := by
    have hEq : (fun z : Euc4 => ‖euc4FstCLM z‖ ^ 2) = fun z => z 0 ^ 2 + z 1 ^ 2 := by
      funext z; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [euc4FstCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    rw [hEq]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff).pow 2)
  have h2 : ContDiff ℝ ∞ (fun z : Euc4 => ‖euc4SndCLM z‖ ^ 2) := by
    have hEq : (fun z : Euc4 => ‖euc4SndCLM z‖ ^ 2) = fun z => z 2 ^ 2 + z 3 ^ 2 := by
      funext z; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    rw [hEq]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff).pow 2)
  exact ((contDiff_sub24BumpWindow _ _ η).comp h1).mul ((contDiff_sub24BumpWindow _ _ η).comp h2)

lemma sub24RadWeight_bounds (η : ℝ) (z : Euc4) :
    0 ≤ sub24RadWeight η z ∧ sub24RadWeight η z ≤ 1 := by
  unfold sub24RadWeight
  have hb1 := sub24BumpWindow_bounds ((63 / 64 : ℝ) ^ 2) ((63 / 64 : ℝ) ^ 2) η (‖euc4FstCLM z‖ ^ 2)
  have hb2 := sub24BumpWindow_bounds ((503 / 512 : ℝ) ^ 2) ((8081 / 8192 : ℝ) ^ 2) η (‖euc4SndCLM z‖ ^ 2)
  exact ⟨mul_nonneg hb1.1 hb2.1, by nlinarith⟩

/-- Decreasing angular cutoff `χ(s) = 1 - smoothTransition ((s - a²) / ((a + η)² - a²))`. -/
def sub24AngChi (a η s : ℝ) : ℝ :=
  1 - Real.smoothTransition ((s - a ^ 2) / ((a + η) ^ 2 - a ^ 2))

lemma contDiff_sub24AngChi (a η : ℝ) : ContDiff ℝ ∞ (sub24AngChi a η) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

lemma sub24AngChi_bounds (a η s : ℝ) : 0 ≤ sub24AngChi a η s ∧ sub24AngChi a η s ≤ 1 := by
  unfold sub24AngChi
  constructor <;> linarith [Real.smoothTransition.nonneg ((s - a ^ 2) / ((a + η) ^ 2 - a ^ 2)),
    Real.smoothTransition.le_one ((s - a ^ 2) / ((a + η) ^ 2 - a ^ 2))]

lemma sub24AngChi_eq_one {a η s : ℝ} (ha : 0 < a) (hη : 0 < η) (hs : s ≤ a ^ 2) :
    sub24AngChi a η s = 1 := by
  unfold sub24AngChi
  have hden : 0 < (a + η) ^ 2 - a ^ 2 := by nlinarith
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)]; ring

lemma sub24AngChi_eq_zero {a η s : ℝ} (ha : 0 < a) (hη : 0 < η) (hs : (a + η) ^ 2 ≤ s) :
    sub24AngChi a η s = 0 := by
  unfold sub24AngChi
  have hden : 0 < (a + η) ^ 2 - a ^ 2 := by nlinarith
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr (by linarith))]; ring

lemma sub24AngChi_antitone {a η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    Antitone (sub24AngChi a η) := by
  intro x y hxy
  unfold sub24AngChi
  have hden : 0 < (a + η) ^ 2 - a ^ 2 := by nlinarith
  have hm := Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith : x - a ^ 2 ≤ y - a ^ 2) hden.le)
  linarith

/-- Smooth 1D monotone angular contraction around `1/16`:
shrinks `[1/16 - a_out, 1/16 + a_out]` linearly by factor `1 - t * (1 - μ)` (`μ = a_in / a_out`),
and fixes all `θ` with `|θ - 1/16| ≥ a_out + η`. -/
def sub24AngMap1D (ε η t θ : ℝ) : ℝ :=
  let a_in := sub24_shiftDev (1 / 16)
  let a_out := sub24_shiftDev ((1 + ε) / 8)
  let μ := a_in / a_out
  1 / 16 + (θ - 1 / 16) * (1 - t * (1 - μ) * sub24AngChi a_out η ((θ - 1 / 16) ^ 2))

lemma contDiff_sub24AngMap1D (ε η : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => sub24AngMap1D ε η p.1 p.2) := by
  unfold sub24AngMap1D
  dsimp only
  exact contDiff_const.add ((contDiff_snd.sub contDiff_const).mul
    (contDiff_const.sub ((contDiff_fst.mul contDiff_const).mul
      ((contDiff_sub24AngChi _ η).comp ((contDiff_snd.sub contDiff_const).pow 2)))))

lemma sub24AngMap1D_eq_self {ε η t θ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 16) (hη : 0 < η)
    (hθ : sub24_shiftDev ((1 + ε) / 8) + η ≤ |θ - 1 / 16|) :
    sub24AngMap1D ε η t θ = θ := by
  have ha : 0 < sub24_shiftDev ((1 + ε) / 8) := by
    linarith [sub24_shiftDev_bounds.2.1, (sub24_shiftDev_eps_bounds hε0 hε).1]
  have hsq : (sub24_shiftDev ((1 + ε) / 8) + η) ^ 2 ≤ (θ - 1 / 16) ^ 2 := by
    have hnn : 0 ≤ sub24_shiftDev ((1 + ε) / 8) + η := by linarith
    have habs : (θ - 1 / 16) ^ 2 = |θ - 1 / 16| ^ 2 := (sq_abs _).symm
    rw [habs]; nlinarith [abs_nonneg (θ - 1 / 16), hθ, hnn]
  unfold sub24AngMap1D
  dsimp only
  rw [sub24AngChi_eq_zero ha hη hsq]; ring

lemma sub24AngMap1D_deriv_ge {ε η t θ : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 16) (hη : 0 < η) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    sub24_shiftDev (1 / 16) / sub24_shiftDev ((1 + ε) / 8) ≤
      deriv (sub24AngMap1D ε η t) θ := by
  set a_in := sub24_shiftDev (1 / 16)
  set a_out := sub24_shiftDev ((1 + ε) / 8)
  set μ := a_in / a_out
  have hsb := sub24_shiftDev_bounds
  have heb := sub24_shiftDev_eps_bounds hε0 hε
  have hain_pos : 0 < a_in := by linarith
  have haout_pos : 0 < a_out := by linarith
  have hμ_pos : 0 < μ := div_pos hain_pos haout_pos
  have hμ_lt : μ < 1 := (div_lt_one haout_pos).mpr (by linarith)
  set u := θ - 1 / 16
  have hchi_cd : DifferentiableAt ℝ (sub24AngChi a_out η) (u ^ 2) :=
    (contDiff_sub24AngChi a_out η).differentiable (by simp) _
  have hchi_nonpos : deriv (sub24AngChi a_out η) (u ^ 2) ≤ 0 := by
    have hanti := sub24AngChi_antitone haout_pos hη
    exact hanti.deriv_nonpos
  have hsq_d : HasDerivAt (fun x : ℝ => (x - 1 / 16) ^ 2) (2 * u) θ := by
    have h1 : HasDerivAt (fun x : ℝ => x - 1 / 16) 1 θ := (hasDerivAt_id θ).sub_const _
    have h2 := h1.pow 2
    convert h2 using 1
    simp [u]
  have hchi_comp : HasDerivAt (fun x : ℝ => sub24AngChi a_out η ((x - 1 / 16) ^ 2))
      (deriv (sub24AngChi a_out η) (u ^ 2) * (2 * u)) θ := by
    have hd : HasDerivAt (sub24AngChi a_out η) (deriv (sub24AngChi a_out η) (u ^ 2)) ((θ - 1 / 16) ^ 2) :=
      hchi_cd.hasDerivAt
    exact HasDerivAt.comp (h := fun x : ℝ => (x - 1 / 16) ^ 2) (h₂ := sub24AngChi a_out η) θ hd hsq_d
  have hfac_d : HasDerivAt
      (fun x : ℝ => 1 - t * (1 - μ) * sub24AngChi a_out η ((x - 1 / 16) ^ 2))
      (-(t * (1 - μ) * (deriv (sub24AngChi a_out η) (u ^ 2) * (2 * u)))) θ := by
    have h1 := (hasDerivAt_const θ (1 : ℝ)).sub (hchi_comp.const_mul (t * (1 - μ)))
    convert h1 using 1; ring
  have hprod_d : HasDerivAt (sub24AngMap1D ε η t)
      (1 * (1 - t * (1 - μ) * sub24AngChi a_out η (u ^ 2)) +
        u * (-(t * (1 - μ) * (deriv (sub24AngChi a_out η) (u ^ 2) * (2 * u))))) θ := by
    have hlin : HasDerivAt (fun x : ℝ => x - 1 / 16) 1 θ := (hasDerivAt_id θ).sub_const _
    have h1 := (hasDerivAt_const θ (1 / 16 : ℝ)).add (hlin.mul hfac_d)
    change HasDerivAt (fun x : ℝ => (1 / 16 : ℝ) + (x - 1 / 16) *
      (1 - t * (1 - μ) * sub24AngChi a_out η ((x - 1 / 16) ^ 2))) _ θ
    convert h1 using 1; ring
  rw [hprod_d.deriv]
  have hcb := sub24AngChi_bounds a_out η (u ^ 2)
  have hprod_le : t * sub24AngChi a_out η (u ^ 2) ≤ 1 := by nlinarith [ht0, ht1, hcb.1, hcb.2]
  have h1 : μ ≤ 1 - t * (1 - μ) * sub24AngChi a_out η (u ^ 2) := by nlinarith [hμ_lt, hprod_le]
  have htm : 0 ≤ t * (1 - μ) := mul_nonneg ht0 (by linarith)
  have htu : 0 ≤ t * (1 - μ) * u ^ 2 := mul_nonneg htm (sq_nonneg u)
  have h2 : 0 ≤ -(2 * t * (1 - μ) * u ^ 2 * deriv (sub24AngChi a_out η) (u ^ 2)) := by
    nlinarith [htu, hchi_nonpos]
  linarith

lemma sub24AngMap1D_bijective {ε η t : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 16) (hη : 0 < η) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    StrictMono (sub24AngMap1D ε η t) ∧ Function.Bijective (sub24AngMap1D ε η t) := by
  have hμ_pos : 0 < sub24_shiftDev (1 / 16) / sub24_shiftDev ((1 + ε) / 8) :=
    div_pos (by linarith [sub24_shiftDev_bounds.1])
      (by linarith [sub24_shiftDev_bounds.2.1, (sub24_shiftDev_eps_bounds hε0 hε).1])
  have hcd : ContDiff ℝ ∞ (sub24AngMap1D ε η t) :=
    (contDiff_sub24AngMap1D ε η).comp (contDiff_const.prodMk contDiff_id)
  have hsm : StrictMono (sub24AngMap1D ε η t) :=
    strictMono_of_deriv_pos fun θ => lt_of_lt_of_le hμ_pos (sub24AngMap1D_deriv_ge hε0 hε hη ht0 ht1)
  refine ⟨hsm, hsm.injective, fun y => ?_⟩
  set R : ℝ := sub24_shiftDev ((1 + ε) / 8) + η + |y - 1 / 16| + 1
  have hR_ge : sub24_shiftDev ((1 + ε) / 8) + η ≤ R := by
    dsimp only [R]; linarith [abs_nonneg (y - 1 / 16)]
  have hlo : sub24AngMap1D ε η t (1 / 16 - R) = 1 / 16 - R :=
    sub24AngMap1D_eq_self hε0 hε hη (by
      rw [show 1 / 16 - R - 1 / 16 = -R by ring, abs_neg, abs_of_nonneg (by
        have := sub24_shiftDev_bounds.2.1; have := (sub24_shiftDev_eps_bounds hε0 hε).1; linarith)]
      exact hR_ge)
  have hhi : sub24AngMap1D ε η t (1 / 16 + R) = 1 / 16 + R :=
    sub24AngMap1D_eq_self hε0 hε hη (by
      rw [show 1 / 16 + R - 1 / 16 = R by ring, abs_of_nonneg (by
        have := sub24_shiftDev_bounds.2.1; have := (sub24_shiftDev_eps_bounds hε0 hε).1; linarith)]
      exact hR_ge)
  have hy_mem : y ∈ Set.Icc (sub24AngMap1D ε η t (1 / 16 - R)) (sub24AngMap1D ε η t (1 / 16 + R)) := by
    rw [hlo, hhi]
    have hb := abs_le.mp (le_rfl : |y - 1 / 16| ≤ |y - 1 / 16|)
    have := sub24_shiftDev_bounds.2.1; have := (sub24_shiftDev_eps_bounds hε0 hε).1
    exact ⟨by dsimp only [R]; linarith, by dsimp only [R]; linarith⟩
  have hle_end : 1 / 16 - R ≤ 1 / 16 + R := by
    have := sub24_shiftDev_bounds.2.1; have := (sub24_shiftDev_eps_bounds hε0 hε).1
    dsimp only [R]; linarith [abs_nonneg (y - 1 / 16)]
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hle_end hcd.continuous.continuousOn hy_mem
  exact ⟨x, hx⟩

/-- Open first-quadrant sub-cone `{0 < z 0, 0 < z 1, z 1 < z 0}` containing the entire angular
support `[1/16 - (a_out + η), 1/16 + (a_out + η)] ⊂ (1/64, 7/64)`. -/
def sub24OpenCone : Set Euc4 :=
  {z : Euc4 | 0 < z 0 ∧ 0 < z 1 ∧ z 1 < z 0}

lemma isOpen_sub24OpenCone : IsOpen sub24OpenCone :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
    ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous))

/-- Compactly-supported smooth angular contraction `Ψ_inv` on `Euc4` (its inverse is our `b_B`-slide!). -/
def sub24AngShrink (ε η : ℝ) (z : Euc4) : Euc4 :=
  if 0 < z 0 ∧ 0 < z 1 ∧ z 1 < z 0 then
    let θ := Real.arctan (z 1 / z 0)
    let δθ := sub24AngMap1D ε η (sub24RadWeight η z) θ - θ
    euc2ProdToEuc4 (rotAngle2D δθ (euc4FstCLM z), euc4SndCLM z)
  else z

lemma sub24AngShrink_fst_norm (ε η : ℝ) (z : Euc4) :
    ‖euc4FstCLM (sub24AngShrink ε η z)‖ = ‖euc4FstCLM z‖ := by
  unfold sub24AngShrink
  split_ifs
  · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_rotAngle2D]
  · rfl

lemma sub24AngShrink_snd (ε η : ℝ) (z : Euc4) :
    euc4SndCLM (sub24AngShrink ε η z) = euc4SndCLM z := by
  unfold sub24AngShrink
  split_ifs
  · change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  · rfl

lemma sub24AngShrink_radWeight (ε η : ℝ) (z : Euc4) :
    sub24RadWeight η (sub24AngShrink ε η z) = sub24RadWeight η z := by
  unfold sub24RadWeight
  rw [sub24AngShrink_fst_norm, sub24AngShrink_snd]

/-- `rotAngle2D (θ' - θ) v` for `v = (v 0, v 1)` in the open first-quadrant cone gives
`‖v‖ • rotAngle2D θ' torusBaseE0`! -/
private lemma sub24_rotAngle_cone_eq {v : Euc 2} (hv0 : 0 < v 0) (hv1 : 0 < v 1) (θ' : ℝ) :
    rotAngle2D (θ' - Real.arctan (v 1 / v 0)) v = ‖v‖ • rotAngle2D θ' torusBaseE0 := by
  set θ := Real.arctan (v 1 / v 0)
  have hcos_pos : 0 < Real.cos θ := Real.cos_arctan_pos _
  have htan : Real.tan θ = v 1 / v 0 := Real.tan_arctan _
  have hsq : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hv0_eq : v 0 = ‖v‖ * Real.cos θ := by
    have hsin_eq : Real.sin θ * v 0 = v 1 * Real.cos θ := by
      have h1 : Real.sin θ / Real.cos θ = v 1 / v 0 := by rw [← Real.tan_eq_sin_div_cos, htan]
      exact (div_eq_div_iff hcos_pos.ne' hv0.ne').mp h1
    have hsq_eq : v 0 ^ 2 = (‖v‖ * Real.cos θ) ^ 2 := by
      have hc2 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have hstep : v 0 ^ 2 = (v 0 ^ 2 + v 1 ^ 2) * Real.cos θ ^ 2 := by
        calc v 0 ^ 2 = v 0 ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [hc2, mul_one]
          _ = v 0 ^ 2 * Real.cos θ ^ 2 + (Real.sin θ * v 0) ^ 2 := by ring
          _ = v 0 ^ 2 * Real.cos θ ^ 2 + (v 1 * Real.cos θ) ^ 2 := by rw [hsin_eq]
          _ = (v 0 ^ 2 + v 1 ^ 2) * Real.cos θ ^ 2 := by ring
      rw [hstep, hsq]; ring
    have hr_nn : 0 ≤ ‖v‖ * Real.cos θ := mul_nonneg (norm_nonneg v) hcos_pos.le
    nlinarith [hsq_eq, hv0, hr_nn]
  have hv1_eq : v 1 = ‖v‖ * Real.sin θ := by
    have hsin_eq : Real.sin θ * v 0 = v 1 * Real.cos θ := by
      have h1 : Real.sin θ / Real.cos θ = v 1 / v 0 := by rw [← Real.tan_eq_sin_div_cos, htan]
      exact (div_eq_div_iff hcos_pos.ne' hv0.ne').mp h1
    rw [hv0_eq] at hsin_eq
    exact mul_right_cancel₀ hcos_pos.ne' (by linarith)
  ext i; fin_cases i
  · simp only [rotAngle2D, torusBaseE0, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp, mul_one, mul_zero, sub_zero]
    rw [hv0_eq, hv1_eq, Real.cos_sub, Real.sin_sub]
    have hc2 := Real.cos_sq_add_sin_sq θ
    calc (Real.cos θ' * Real.cos θ + Real.sin θ' * Real.sin θ) * (‖v‖ * Real.cos θ) -
          (Real.sin θ' * Real.cos θ - Real.cos θ' * Real.sin θ) * (‖v‖ * Real.sin θ)
        = ‖v‖ * Real.cos θ' * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = ‖v‖ * Real.cos θ' := by rw [hc2, mul_one]
  · simp only [rotAngle2D, torusBaseE0, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp, mul_one, mul_zero, add_zero]
    rw [hv0_eq, hv1_eq, Real.cos_sub, Real.sin_sub]
    have hc2 := Real.cos_sq_add_sin_sq θ
    calc (Real.sin θ' * Real.cos θ - Real.cos θ' * Real.sin θ) * (‖v‖ * Real.cos θ) +
          (Real.cos θ' * Real.cos θ + Real.sin θ' * Real.sin θ) * (‖v‖ * Real.sin θ)
        = ‖v‖ * Real.sin θ' * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = ‖v‖ * Real.sin θ' := by rw [hc2, mul_one]

/-- On `sub24OpenCone`, `sub24AngShrink` maps the cone into itself and satisfies exact angle update
`arctan (w 1 / w 0) = sub24AngMap1D ε η (sub24RadWeight η z) (arctan (z 1 / z 0))`. -/
lemma sub24AngShrink_on_cone {ε η : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 16) (hη0 : 0 < η) (hη : η ≤ 1 / 256)
    {z : Euc4} (hz : z ∈ sub24OpenCone) :
    let w := sub24AngShrink ε η z
    w ∈ sub24OpenCone ∧
    Real.arctan (w 1 / w 0) = sub24AngMap1D ε η (sub24RadWeight η z) (Real.arctan (z 1 / z 0)) := by
  intro w
  have hw_def : w = euc2ProdToEuc4 (rotAngle2D (sub24AngMap1D ε η (sub24RadWeight η z)
      (Real.arctan (z 1 / z 0)) - Real.arctan (z 1 / z 0)) (euc4FstCLM z), euc4SndCLM z) := by
    simp [w, sub24AngShrink, hz.1, hz.2.1, hz.2.2]
  set θ := Real.arctan (z 1 / z 0)
  set θ' := sub24AngMap1D ε η (sub24RadWeight η z) θ
  have hr_pos : 0 < ‖euc4FstCLM z‖ := by
    have h := PiLp.norm_apply_le (euc4FstCLM z) (0 : Fin 2)
    have h0 : (euc4FstCLM z) 0 = z 0 := by simp [euc4FstCLM, euc4ToEuc2Prod]
    rw [h0, Real.norm_eq_abs, abs_of_pos hz.1] at h; linarith [hz.1]
  have hθ0 : 0 < θ := Real.arctan_pos.mpr (div_pos hz.2.1 hz.1)
  have hθ_lt : θ < Real.pi / 4 := by
    rw [← Real.arctan_one]; exact Real.arctan_strictMono ((div_lt_one hz.1).mpr hz.2.2)
  have hb_lt : sub24_shiftDev ((1 + ε) / 8) + η < 7 / 128 := by
    linarith [(sub24_shiftDev_eps_bounds hε0 hε).2]
  have htb := sub24RadWeight_bounds η z
  have hsm := (sub24AngMap1D_bijective hε0 hε hη0 htb.1 htb.2).1
  have hθ'_bounds : 0 < θ' ∧ θ' < Real.pi / 4 := by
    set R := sub24_shiftDev ((1 + ε) / 8) + η
    have hR_pos : 0 < R := by
      dsimp only [R]; linarith [sub24_shiftDev_bounds.2.1, (sub24_shiftDev_eps_bounds hε0 hε).1]
    have hfix_lo : sub24AngMap1D ε η (sub24RadWeight η z) (1 / 16 - R) = 1 / 16 - R :=
      sub24AngMap1D_eq_self hε0 hε hη0 (by
        rw [show 1 / 16 - R - 1 / 16 = -R by ring, abs_neg, abs_of_pos hR_pos])
    have hfix_hi : sub24AngMap1D ε η (sub24RadWeight η z) (1 / 16 + R) = 1 / 16 + R :=
      sub24AngMap1D_eq_self hε0 hε hη0 (by
        rw [show 1 / 16 + R - 1 / 16 = R by ring, abs_of_pos hR_pos])
    have hlo_pos : 0 < 1 / 16 - R := by dsimp only [R]; linarith
    have hhi_lt : 1 / 16 + R < Real.pi / 4 := by dsimp only [R]; linarith [Real.pi_gt_three]
    constructor
    · by_cases hlt : θ < 1 / 16 - R
      · have hfix : θ' = θ := sub24AngMap1D_eq_self hε0 hε hη0 (by
          rw [abs_of_neg (by linarith)]; dsimp only [R] at hlt; linarith)
        rw [hfix]; exact hθ0
      · push Not at hlt
        calc (0 : ℝ) < 1 / 16 - R := hlo_pos
          _ = sub24AngMap1D ε η (sub24RadWeight η z) (1 / 16 - R) := hfix_lo.symm
          _ ≤ θ' := hsm.monotone hlt
    · by_cases hgt : 1 / 16 + R < θ
      · have hfix : θ' = θ := sub24AngMap1D_eq_self hε0 hε hη0 (by
          rw [abs_of_pos (by linarith)]; dsimp only [R] at hgt; linarith)
        rw [hfix]; exact hθ_lt
      · push Not at hgt
        calc θ' ≤ sub24AngMap1D ε η (sub24RadWeight η z) (1 / 16 + R) := hsm.monotone hgt
          _ = 1 / 16 + R := hfix_hi
          _ < Real.pi / 4 := hhi_lt
  have hrot : rotAngle2D (θ' - θ) (euc4FstCLM z) = ‖euc4FstCLM z‖ • rotAngle2D θ' torusBaseE0 := by
    have h := sub24_rotAngle_cone_eq (v := euc4FstCLM z) hz.1 hz.2.1 θ'
    simpa [θ, euc4FstCLM, euc4ToEuc2Prod] using h
  have hw0 : w 0 = ‖euc4FstCLM z‖ * Real.cos θ' := by
    have : (euc4FstCLM w) 0 = (rotAngle2D (θ' - θ) (euc4FstCLM z)) 0 := by
      rw [hw_def]; simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hrot] at this
    simpa [euc4FstCLM, euc4ToEuc2Prod, rotAngle2D, torusBaseE0] using this
  have hw1 : w 1 = ‖euc4FstCLM z‖ * Real.sin θ' := by
    have : (euc4FstCLM w) 1 = (rotAngle2D (θ' - θ) (euc4FstCLM z)) 1 := by
      rw [hw_def]; simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hrot] at this
    simpa [euc4FstCLM, euc4ToEuc2Prod, rotAngle2D, torusBaseE0] using this
  have hcos_pos : 0 < Real.cos θ' :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hsin_pos : 0 < Real.sin θ' := Real.sin_pos_of_pos_of_lt_pi hθ'_bounds.1 (by linarith [Real.pi_gt_three])
  have hsin_lt_cos : Real.sin θ' < Real.cos θ' := by
    have htan_lt : Real.tan θ' < 1 := by
      rw [← Real.tan_pi_div_four]
      exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hθ'_bounds.1.le (by linarith [Real.pi_gt_three]) hθ'_bounds.2
    rw [Real.tan_eq_sin_div_cos, div_lt_one hcos_pos] at htan_lt
    exact htan_lt
  refine ⟨⟨by rw [hw0]; positivity, by rw [hw1]; positivity,
    by rw [hw0, hw1]; exact mul_lt_mul_of_pos_left hsin_lt_cos hr_pos⟩, ?_⟩
  rw [hw0, hw1, mul_div_mul_left _ _ hr_pos.ne', ← Real.tan_eq_sin_div_cos]
  exact Real.arctan_tan (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])

lemma sub24AngShrink_eq_self_outside_wedge {ε η : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 16) (hη0 : 0 < η) (hη : η ≤ 1 / 256)
    {z : Euc4} (hz : ¬ (z ∈ sub24OpenCone ∧
      |Real.arctan (z 1 / z 0) - 1 / 16| < sub24_shiftDev ((1 + ε) / 8) + η)) :
    sub24AngShrink ε η z = z := by
  unfold sub24AngShrink
  split_ifs with hc
  · have hge : sub24_shiftDev ((1 + ε) / 8) + η ≤ |Real.arctan (z 1 / z 0) - 1 / 16| :=
      not_lt.mp fun hlt => hz ⟨hc, hlt⟩
    dsimp only
    rw [sub24AngMap1D_eq_self hε0 hε hη0 hge, sub_self, rotAngle2D_zero]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  · rfl

lemma sub24AngShrink_eq_self_of_radWeight_zero (ε η : ℝ) {z : Euc4}
    (h0 : sub24RadWeight η z = 0) :
    sub24AngShrink ε η z = z := by
  unfold sub24AngShrink
  split_ifs
  · dsimp only
    have hmap : sub24AngMap1D ε η 0 (Real.arctan (z 1 / z 0)) = Real.arctan (z 1 / z 0) := by
      unfold sub24AngMap1D; ring
    rw [h0, hmap, sub_self, rotAngle2D_zero]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  · rfl

private lemma contDiff_rotAngle2D_joint : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => rotAngle2D p.1 p.2) := by
  unfold rotAngle2D
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact ((Real.contDiff_cos.comp contDiff_fst).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd)).sub
      ((Real.contDiff_sin.comp contDiff_fst).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd))
  · exact ((Real.contDiff_sin.comp contDiff_fst).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd)).add
      ((Real.contDiff_cos.comp contDiff_fst).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd))

lemma contDiff_sub24AngShrink {ε η : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 16) (hη0 : 0 < η) (hη : η ≤ 1 / 256) :
    ContDiff ℝ ∞ (sub24AngShrink ε η) := by
  rw [contDiff_iff_contDiffAt]; intro z₀
  have hR_lt : sub24_shiftDev ((1 + ε) / 8) + η < 7 / 128 := by
    linarith [(sub24_shiftDev_eps_bounds hε0 hε).2]
  by_cases hz : z₀ ∈ sub24OpenCone
  · let δθ_fn : Euc4 → ℝ := fun z =>
      sub24AngMap1D ε η (sub24RadWeight η z) (Real.arctan (z 1 / z 0)) - Real.arctan (z 1 / z 0)
    have hcd_cone : ContDiffAt ℝ ∞
        (fun z : Euc4 => (EuclideanSpace.equiv (Fin 4) ℝ).symm
          (fun i : Fin 4 => match i with
            | ⟨0, _⟩ => Real.cos (δθ_fn z) * z 0 - Real.sin (δθ_fn z) * z 1
            | ⟨1, _⟩ => Real.sin (δθ_fn z) * z 0 + Real.cos (δθ_fn z) * z 1
            | ⟨2, _⟩ => z 2
            | ⟨3, _⟩ => z 3)) z₀ := by
      have hp0 : ContDiffAt ℝ ∞ (fun z : Euc4 => z 0) z₀ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt
      have hp1 : ContDiffAt ℝ ∞ (fun z : Euc4 => z 1) z₀ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffAt
      have hp2 : ContDiffAt ℝ ∞ (fun z : Euc4 => z 2) z₀ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.contDiffAt
      have hp3 : ContDiffAt ℝ ∞ (fun z : Euc4 => z 3) z₀ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffAt
      have hθ : ContDiffAt ℝ ∞ (fun z : Euc4 => Real.arctan (z 1 / z 0)) z₀ :=
        Real.contDiff_arctan.contDiffAt.comp z₀ (hp1.div hp0 hz.1.ne')
      have hδ : ContDiffAt ℝ ∞ δθ_fn z₀ :=
        ((contDiff_sub24AngMap1D ε η).contDiffAt.comp z₀
          ((contDiff_sub24RadWeight η).contDiffAt.prodMk hθ)).sub hθ
      have hcos : ContDiffAt ℝ ∞ (fun z : Euc4 => Real.cos (δθ_fn z)) z₀ :=
        Real.contDiff_cos.contDiffAt.comp z₀ hδ
      have hsin : ContDiffAt ℝ ∞ (fun z : Euc4 => Real.sin (δθ_fn z)) z₀ :=
        Real.contDiff_sin.contDiffAt.comp z₀ hδ
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z₀
        (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact (hcos.mul hp0).sub (hsin.mul hp1)
      · exact (hsin.mul hp0).add (hcos.mul hp1)
      · exact hp2
      · exact hp3
    refine hcd_cone.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_sub24OpenCone.mem_nhds hz] with z hzc
    have hEq : sub24AngShrink ε η z =
        euc2ProdToEuc4 (rotAngle2D (δθ_fn z) (euc4FstCLM z), euc4SndCLM z) := by
      unfold sub24AngShrink; split_ifs with h
      · rfl
      · exact absurd hzc h
    rw [hEq]
    ext i; fin_cases i <;> simp [euc2ProdToEuc4, rotAngle2D, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod]
  · -- Outside `sub24OpenCone`: the angular wedge `[1/16 - R, 1/16 + R] ⊂ [1/128, 15/128]` has
    -- `z 1 / z 0 ∈ [tan (1/128), tan (15/128)] ⊂ [1/200, 1/4]`, so outside `{0 < z 0 ∧ z 0 / 200 < z 1 ∧ z 1 < z 0 / 4}`
    -- (a closed subset of `sub24OpenCone`), `sub24AngShrink = id` on an open neighborhood!
    have hK_cl : IsClosed {z : Euc4 | ‖euc4FstCLM z‖ ≥ 1 / 2 ∧
        0 ≤ z 0 ∧ z 0 / 200 ≤ z 1 ∧ z 1 ≤ z 0 / 2} :=
      (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter <|
        (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter <|
          (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.div_const 200)
              (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous).inter
            (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
              ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.div_const 2))
    have hz0_not : z₀ ∉ {z : Euc4 | ‖euc4FstCLM z‖ ≥ 1 / 2 ∧
        0 ≤ z 0 ∧ z 0 / 200 ≤ z 1 ∧ z 1 ≤ z 0 / 2} := by
      rintro ⟨hn, h0, h1, h2⟩
      have h0p : 0 < z₀ 0 := by
        by_contra hle
        have heq0 : z₀ 0 = 0 := le_antisymm (not_lt.mp hle) h0
        have heq1 : z₀ 1 = 0 := le_antisymm (by linarith) (by linarith)
        have hsq : ‖euc4FstCLM z₀‖ ^ 2 = 0 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [euc4FstCLM, euc4ToEuc2Prod, heq0, heq1]
        nlinarith
      exact hz ⟨h0p, by linarith, by linarith⟩
    refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hK_cl.isOpen_compl.mem_nhds hz0_not] with z hz_out
    by_cases hrw : sub24RadWeight η z = 0
    · exact sub24AngShrink_eq_self_of_radWeight_zero ε η hrw
    · apply sub24AngShrink_eq_self_outside_wedge hε0 hε hη0 hη
      rintro ⟨hzc, hlt⟩
      apply hz_out
      have hn1_sq : (63 / 64 : ℝ) ^ 2 - η < ‖euc4FstCLM z‖ ^ 2 := by
        by_contra hle
        push Not at hle
        have h0 : sub24BumpWindow ((63 / 64 : ℝ) ^ 2) ((63 / 64 : ℝ) ^ 2) η (‖euc4FstCLM z‖ ^ 2) = 0 :=
          sub24BumpWindow_eq_zero_of_le hη0 hle
        exact hrw (by unfold sub24RadWeight; rw [h0, zero_mul])
      have hn1 : 1 / 2 ≤ ‖euc4FstCLM z‖ := by nlinarith [norm_nonneg (euc4FstCLM z)]
      have hθ_b := abs_le.mp hlt.le
      have hθ_lo : 1 / 128 < Real.arctan (z 1 / z 0) := by linarith
      have hθ_hi : Real.arctan (z 1 / z 0) < 1 / 4 := by linarith
      have htan_eq : z 1 / z 0 = Real.tan (Real.arctan (z 1 / z 0)) := (Real.tan_arctan _).symm
      have htan_lo : 1 / 200 ≤ Real.tan (Real.arctan (z 1 / z 0)) := by
        set θz := Real.arctan (z 1 / z 0)
        have hcos_le : Real.cos θz ≤ 1 := Real.cos_le_one _
        have hcos_pos : 0 < Real.cos θz := Real.cos_arctan_pos _
        have hθ_sq : θz ^ 2 ≤ 1 / 16 := by nlinarith
        have hθ_cube : θz ^ 3 ≤ θz / 16 := by nlinarith [show θz ^ 3 = θz ^ 2 * θz by ring]
        have hsin_gt : 1 / 200 < Real.sin θz := by
          have hs := Real.sin_gt_sub_cube (x := θz) (by linarith)
          nlinarith
        rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos_pos]; nlinarith
      have htan_hi : Real.tan (Real.arctan (z 1 / z 0)) ≤ 1 / 2 := by
        have hcos_ge : 1 - (1 / 4 : ℝ) ^ 2 / 2 ≤ Real.cos (Real.arctan (z 1 / z 0)) := by
          have h := Real.one_sub_sq_div_two_le_cos (x := Real.arctan (z 1 / z 0))
          nlinarith
        have hcos_pos : 0 < Real.cos (Real.arctan (z 1 / z 0)) := Real.cos_arctan_pos _
        have hsin_lt : Real.sin (Real.arctan (z 1 / z 0)) < 1 / 4 :=
          (Real.sin_lt (by linarith)).trans hθ_hi
        rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcos_pos]; nlinarith
      rw [← htan_eq] at htan_lo htan_hi
      have h1 := (le_div_iff₀ hzc.1).mp htan_lo
      have h2 := (div_le_iff₀ hzc.1).mp htan_hi
      exact ⟨hn1, hzc.1.le, by linarith, by linarith⟩

lemma sub24AngShrink_bijective {ε η : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 16) (hη0 : 0 < η) (hη : η ≤ 1 / 256) :
    Function.Bijective (sub24AngShrink ε η) := by
  have hmem_cone_iff : ∀ z : Euc4, sub24AngShrink ε η z ∈ sub24OpenCone ↔ z ∈ sub24OpenCone := by
    intro z; constructor
    · intro hw
      by_contra hnz
      have heq : sub24AngShrink ε η z = z := by
        unfold sub24AngShrink; split_ifs with h
        · exact absurd h hnz
        · rfl
      exact hnz (heq ▸ hw)
    · intro hz; exact (sub24AngShrink_on_cone hε0 hε hη0 hη hz).1
  constructor
  · intro x y hxy
    by_cases hx : x ∈ sub24OpenCone
    · have hy : y ∈ sub24OpenCone := (hmem_cone_iff y).mp (hxy ▸ (sub24AngShrink_on_cone hε0 hε hη0 hη hx).1)
      have hsnd : euc4SndCLM x = euc4SndCLM y := by
        rw [← sub24AngShrink_snd ε η x, ← sub24AngShrink_snd ε η y, hxy]
      have hfn : ‖euc4FstCLM x‖ = ‖euc4FstCLM y‖ := by
        rw [← sub24AngShrink_fst_norm ε η x, ← sub24AngShrink_fst_norm ε η y, hxy]
      have hrw : sub24RadWeight η x = sub24RadWeight η y := by
        rw [← sub24AngShrink_radWeight ε η x, ← sub24AngShrink_radWeight ε η y, hxy]
      have ha_eq : sub24AngMap1D ε η (sub24RadWeight η x) (Real.arctan (x 1 / x 0)) =
          sub24AngMap1D ε η (sub24RadWeight η x) (Real.arctan (y 1 / y 0)) := by
        rw [← (sub24AngShrink_on_cone hε0 hε hη0 hη hx).2, hxy,
          (sub24AngShrink_on_cone hε0 hε hη0 hη hy).2, ← hrw]
      have htb := sub24RadWeight_bounds η x
      have hθ_eq : Real.arctan (x 1 / x 0) = Real.arctan (y 1 / y 0) :=
        (sub24AngMap1D_bijective hε0 hε hη0 htb.1 htb.2).2.1 ha_eq
      have hfst_eq : euc4FstCLM x = euc4FstCLM y := by
        have hx_rot : euc4FstCLM x = ‖euc4FstCLM x‖ • rotAngle2D (Real.arctan (x 1 / x 0)) torusBaseE0 := by
          have h := sub24_rotAngle_cone_eq (v := euc4FstCLM x) hx.1 hx.2.1 (Real.arctan (x 1 / x 0))
          simpa [rotAngle2D_zero, euc4FstCLM, euc4ToEuc2Prod] using h
        have hy_rot : euc4FstCLM y = ‖euc4FstCLM y‖ • rotAngle2D (Real.arctan (y 1 / y 0)) torusBaseE0 := by
          have h := sub24_rotAngle_cone_eq (v := euc4FstCLM y) hy.1 hy.2.1 (Real.arctan (y 1 / y 0))
          simpa [rotAngle2D_zero, euc4FstCLM, euc4ToEuc2Prod] using h
        rw [hx_rot, hy_rot, hfn, hθ_eq]
      calc x = euc2ProdToEuc4 (euc4FstCLM x, euc4SndCLM x) := (euc2ProdToEuc4_euc4ToEuc2Prod x).symm
        _ = euc2ProdToEuc4 (euc4FstCLM y, euc4SndCLM y) := by rw [hfst_eq, hsnd]
        _ = y := euc2ProdToEuc4_euc4ToEuc2Prod y
    · have hny : y ∉ sub24OpenCone := fun hy => hx ((hmem_cone_iff x).mp (hxy.symm ▸ (sub24AngShrink_on_cone hε0 hε hη0 hη hy).1))
      have h1 : sub24AngShrink ε η x = x := sub24AngShrink_eq_self_outside_wedge hε0 hε hη0 hη (fun h => hx h.1)
      have h2 : sub24AngShrink ε η y = y := sub24AngShrink_eq_self_outside_wedge hε0 hε hη0 hη (fun h => hny h.1)
      rw [← h1, hxy, h2]
  · intro w
    by_cases hw : w ∈ sub24OpenCone
    · set t := sub24RadWeight η w
      have htb := sub24RadWeight_bounds η w
      obtain ⟨θ, hθ_eq⟩ := (sub24AngMap1D_bijective hε0 hε hη0 htb.1 htb.2).2.2 (Real.arctan (w 1 / w 0))
      have hθ_b : 0 < θ ∧ θ < Real.pi / 4 := by
        have hθw0 : 0 < Real.arctan (w 1 / w 0) := Real.arctan_pos.mpr (div_pos hw.2.1 hw.1)
        have hθw1 : Real.arctan (w 1 / w 0) < Real.pi / 4 := by
          rw [← Real.arctan_one]; exact Real.arctan_strictMono ((div_lt_one hw.1).mpr hw.2.2)
        have hR_lt : sub24_shiftDev ((1 + ε) / 8) + η < 7 / 128 := by
          linarith [(sub24_shiftDev_eps_bounds hε0 hε).2]
        have hsm := (sub24AngMap1D_bijective hε0 hε hη0 htb.1 htb.2).1
        constructor
        · by_contra hle; push Not at hle
          have h1 : sub24AngMap1D ε η t θ ≤ sub24AngMap1D ε η t 0 := hsm.monotone hle
          have h0 : sub24AngMap1D ε η t 0 = 0 := sub24AngMap1D_eq_self hε0 hε hη0 (by
            rw [zero_sub, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]; linarith)
          linarith
        · by_contra hge; push Not at hge
          have h1 : sub24AngMap1D ε η t (Real.pi / 4) ≤ sub24AngMap1D ε η t θ := hsm.monotone hge
          have hpi : sub24AngMap1D ε η t (Real.pi / 4) = Real.pi / 4 := sub24AngMap1D_eq_self hε0 hε hη0 (by
            rw [abs_of_pos (by linarith [Real.pi_gt_three])]; linarith [Real.pi_gt_three])
          linarith
      let z : Euc4 := euc2ProdToEuc4 (‖euc4FstCLM w‖ • rotAngle2D θ torusBaseE0, euc4SndCLM w)
      have hr_pos : 0 < ‖euc4FstCLM w‖ := by
        have h := PiLp.norm_apply_le (euc4FstCLM w) (0 : Fin 2)
        have h0 : (euc4FstCLM w) 0 = w 0 := by simp [euc4FstCLM, euc4ToEuc2Prod]
        rw [h0, Real.norm_eq_abs, abs_of_pos hw.1] at h; linarith [hw.1]
      have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_b.1 (by linarith [Real.pi_gt_three])
      have hsin_lt_cos : Real.sin θ < Real.cos θ := by
        have htan_lt : Real.tan θ < 1 := by
          rw [← Real.tan_pi_div_four]
          exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hθ_b.1.le (by linarith [Real.pi_gt_three]) hθ_b.2
        rwa [Real.tan_eq_sin_div_cos, div_lt_one hcos_pos] at htan_lt
      have hz0 : z 0 = ‖euc4FstCLM w‖ * Real.cos θ := by simp [z, euc2ProdToEuc4, rotAngle2D, torusBaseE0]
      have hz1 : z 1 = ‖euc4FstCLM w‖ * Real.sin θ := by simp [z, euc2ProdToEuc4, rotAngle2D, torusBaseE0]
      have hz_cone : z ∈ sub24OpenCone :=
        ⟨by rw [hz0]; exact mul_pos hr_pos hcos_pos, by rw [hz1]; exact mul_pos hr_pos hsin_pos,
         by rw [hz0, hz1]; exact mul_lt_mul_of_pos_left hsin_lt_cos hr_pos⟩
      have hzf_n : ‖euc4FstCLM z‖ = ‖euc4FstCLM w‖ := by
        change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hr_pos.le,
          norm_rotAngle2D, norm_torusBaseE0, mul_one]
      have hzs : euc4SndCLM z = euc4SndCLM w := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hzt : sub24RadWeight η z = t := by
        dsimp only [t, sub24RadWeight]; rw [hzf_n, hzs]
      have hz_arc : Real.arctan (z 1 / z 0) = θ := by
        rw [hz0, hz1, mul_div_mul_left _ _ hr_pos.ne', ← Real.tan_eq_sin_div_cos]
        exact Real.arctan_tan (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
      refine ⟨z, ?_⟩
      have hw' := sub24AngShrink_on_cone hε0 hε hη0 hη hz_cone
      have hf_eq : euc4FstCLM (sub24AngShrink ε η z) = euc4FstCLM w := by
        have h1 : euc4FstCLM (sub24AngShrink ε η z) =
            ‖euc4FstCLM (sub24AngShrink ε η z)‖ •
              rotAngle2D (Real.arctan ((sub24AngShrink ε η z) 1 / (sub24AngShrink ε η z) 0)) torusBaseE0 := by
          have h := sub24_rotAngle_cone_eq (v := euc4FstCLM (sub24AngShrink ε η z)) hw'.1.1 hw'.1.2.1
            (Real.arctan ((sub24AngShrink ε η z) 1 / (sub24AngShrink ε η z) 0))
          simpa [rotAngle2D_zero, euc4FstCLM, euc4ToEuc2Prod] using h
        have h2 : euc4FstCLM w = ‖euc4FstCLM w‖ • rotAngle2D (Real.arctan (w 1 / w 0)) torusBaseE0 := by
          have h := sub24_rotAngle_cone_eq (v := euc4FstCLM w) hw.1 hw.2.1 (Real.arctan (w 1 / w 0))
          simpa [rotAngle2D_zero, euc4FstCLM, euc4ToEuc2Prod] using h
        rw [h1, h2, sub24AngShrink_fst_norm, hzf_n, hw'.2, hzt, hz_arc, hθ_eq]
      have hs_eq : euc4SndCLM (sub24AngShrink ε η z) = euc4SndCLM w := by
        rw [sub24AngShrink_snd, hzs]
      calc sub24AngShrink ε η z
          = euc2ProdToEuc4 (euc4FstCLM (sub24AngShrink ε η z), euc4SndCLM (sub24AngShrink ε η z)) :=
            (euc2ProdToEuc4_euc4ToEuc2Prod _).symm
        _ = euc2ProdToEuc4 (euc4FstCLM w, euc4SndCLM w) := by rw [hf_eq, hs_eq]
        _ = w := euc2ProdToEuc4_euc4ToEuc2Prod w
    · exact ⟨w, sub24AngShrink_eq_self_outside_wedge hε0 hε hη0 hη (fun h => hw h.1)⟩

/-- Everywhere bijective derivative of `sub24AngShrink ε η` via norm preservation + circle-tangent derivative! -/
lemma sub24AngShrink_bijective_fderiv {ε η : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 16) (hη0 : 0 < η) (hη : η ≤ 1 / 256) (z : Euc4) :
    Function.Bijective (fderiv ℝ (sub24AngShrink ε η) z) := by
  have hcd := contDiff_sub24AngShrink hε0 hε hη0 hη
  have hdiff : DifferentiableAt ℝ (sub24AngShrink ε η) z := (hcd.differentiable (by simp)) z
  have hinj : Function.Injective (fderiv ℝ (sub24AngShrink ε η) z) := by
    rw [injective_iff_map_eq_zero]; intro v hv
    by_cases hz : z ∈ sub24OpenCone
    · -- Step 1: `euc4SndCLM v = 0` from `euc4SndCLM ∘ f = euc4SndCLM`.
      have hv_snd : euc4SndCLM v = 0 := by
        have hcomp : fderiv ℝ (fun w => euc4SndCLM (sub24AngShrink ε η w)) z = euc4SndCLM := by
          have heq : (fun w => euc4SndCLM (sub24AngShrink ε η w)) = euc4SndCLM :=
            funext (sub24AngShrink_snd ε η)
          rw [heq]; exact euc4SndCLM.fderiv
        have hch := fderiv_comp z euc4SndCLM.differentiableAt hdiff
        have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L v) (hch.symm.trans hcomp)
        simp only [ContinuousLinearMap.comp_apply, euc4SndCLM.fderiv, hv, map_zero] at h1
        exact h1.symm
      -- Step 2: `z 0 * v 0 + z 1 * v 1 = 0` from `(f w) 0 ^ 2 + (f w) 1 ^ 2 = w 0 ^ 2 + w 1 ^ 2`.
      have hsq_eq_fn : (fun w : Euc4 => w 0 ^ 2 + w 1 ^ 2) ∘ sub24AngShrink ε η =
          fun w : Euc4 => w 0 ^ 2 + w 1 ^ 2 := by
        funext w
        have h := congrArg (fun a : ℝ => a ^ 2) (sub24AngShrink_fst_norm ε η w)
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two] at h
        simpa [Function.comp_apply, euc4FstCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs] using h
      have hsq_d : ∀ x : Euc4, HasFDerivAt (fun w : Euc4 => w 0 ^ 2 + w 1 ^ 2)
          ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) : Euc4 →L[ℝ] ℝ) +
           (2 * x 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) : Euc4 →L[ℝ] ℝ)) x := fun x => by
        have hd0 : HasFDerivAt (fun w : Euc4 => w 0 ^ 2)
            ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) : Euc4 →L[ℝ] ℝ)) x := by
          have hp := (hasDerivAt_pow 2 (x 0)).comp_hasFDerivAt x
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt
          have hp' : HasFDerivAt (fun w : Euc4 => w 0 ^ 2)
              ((((2 : ℕ) : ℝ) * x 0 ^ (2 - 1)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) : Euc4 →L[ℝ] ℝ)) x := hp
          rwa [show ((2 : ℕ) : ℝ) * x 0 ^ (2 - 1) = 2 * x 0 by norm_num] at hp'
        have hd1 : HasFDerivAt (fun w : Euc4 => w 1 ^ 2)
            ((2 * x 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) : Euc4 →L[ℝ] ℝ)) x := by
          have hp := (hasDerivAt_pow 2 (x 1)).comp_hasFDerivAt x
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt
          have hp' : HasFDerivAt (fun w : Euc4 => w 1 ^ 2)
              ((((2 : ℕ) : ℝ) * x 1 ^ (2 - 1)) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) : Euc4 →L[ℝ] ℝ)) x := hp
          rwa [show ((2 : ℕ) : ℝ) * x 1 ^ (2 - 1) = 2 * x 1 by norm_num] at hp'
        exact hd0.add hd1
      have hcomp_sq := (hsq_d (sub24AngShrink ε η z)).comp z hdiff.hasFDerivAt
      rw [hsq_eq_fn] at hcomp_sq
      have heq_f := hcomp_sq.unique (hsq_d z)
      have horth_c : z 0 * v 0 + z 1 * v 1 = 0 := by
        have h1 := congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) heq_f
        simp only [ContinuousLinearMap.comp_apply, FunLike.coe_add,
          FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hv, map_zero] at h1
        change 0 = (2 * z 0) * v 0 + (2 * z 1) * v 1 at h1
        linarith
      -- Therefore `euc4FstCLM v = c • (-z 1, z 0)` for some `c : ℝ`!
      set r_sq : ℝ := z 0 ^ 2 + z 1 ^ 2
      have hrsq_pos : 0 < r_sq := by dsimp only [r_sq]; nlinarith [hz.1, hz.2.1]
      set c : ℝ := (-z 1 * v 0 + z 0 * v 1) / r_sq
      have hv_tan : euc4FstCLM v = c • (WithLp.toLp 2 ![-z 1, z 0] : Euc 2) := by
        ext i; fin_cases i
        · change v 0 = ((-z 1 * v 0 + z 0 * v 1) / r_sq) * (-z 1)
          rw [div_mul_eq_mul_div, eq_div_iff hrsq_pos.ne']
          dsimp only [r_sq]; linear_combination z 0 * horth_c
        · change v 1 = ((-z 1 * v 0 + z 0 * v 1) / r_sq) * z 0
          rw [div_mul_eq_mul_div, eq_div_iff hrsq_pos.ne']
          dsimp only [r_sq]; linear_combination z 1 * horth_c
      -- Step 3: Differentiate along circle `γ(τ) = (rotAngle2D τ (euc4FstCLM z), euc4SndCLM z)`:
      -- `γ'(0) = ((-z 1, z 0), 0)`, and `arctan ((f (γ τ)) 1 / (f (γ τ)) 0) = sub24AngMap1D (t z) (θ + τ)`!
      let γ : ℝ → Euc4 := fun τ => euc2ProdToEuc4 (rotAngle2D τ (euc4FstCLM z), euc4SndCLM z)
      have hγ0 : γ 0 = z := by
        dsimp only [γ]; rw [rotAngle2D_zero]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
      have hγ_d : HasDerivAt γ (euc2ProdToEuc4 (WithLp.toLp 2 ![-z 1, z 0], 0)) 0 := by
        have hrot_pi : HasDerivAt (fun τ : ℝ => (rotAngle2D τ (euc4FstCLM z)).ofLp)
            (![-z 1, z 0] : Fin 2 → ℝ) 0 := by
          rw [hasDerivAt_pi]; intro i; fin_cases i
          · have h1 := ((Real.hasDerivAt_cos 0).mul_const (z 0)).sub ((Real.hasDerivAt_sin 0).mul_const (z 1))
            convert h1 using 1
            · funext τ; simp [rotAngle2D, euc4FstCLM, euc4ToEuc2Prod]
            · simp
          · have h1 := ((Real.hasDerivAt_sin 0).mul_const (z 0)).add ((Real.hasDerivAt_cos 0).mul_const (z 1))
            convert h1 using 1
            · funext τ; simp [rotAngle2D, euc4FstCLM, euc4ToEuc2Prod]
            · simp
        have hrot_d : HasDerivAt (fun τ : ℝ => rotAngle2D τ (euc4FstCLM z)) (WithLp.toLp 2 ![-z 1, z 0]) 0 :=
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt
            0 hrot_pi
        exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0
          (hrot_d.prodMk (hasDerivAt_const 0 (euc4SndCLM z)))
      have hv_eq_c : v = c • euc2ProdToEuc4 (WithLp.toLp 2 ![-z 1, z 0], 0) := by
        calc v = euc2ProdToEuc4 (euc4FstCLM v, euc4SndCLM v) := (euc2ProdToEuc4_euc4ToEuc2Prod v).symm
          _ = euc2ProdToEuc4 (c • WithLp.toLp 2 ![-z 1, z 0], 0) := by rw [hv_tan, hv_snd]
          _ = euc2ProdToEuc4CLM (c • (WithLp.toLp 2 ![-z 1, z 0], (0 : Euc 2))) := by
              change euc2ProdToEuc4 _ = euc2ProdToEuc4 _; congr 1; ext <;> simp
          _ = c • euc2ProdToEuc4 (WithLp.toLp 2 ![-z 1, z 0], 0) := map_smul euc2ProdToEuc4CLM _ _
      -- Differentiate `G(w) := Real.arctan (w 1 / w 0)` along `f ∘ γ` at `τ = 0`:
      set w0 := sub24AngShrink ε η z
      have hw0_cone : w0 ∈ sub24OpenCone := (sub24AngShrink_on_cone hε0 hε hη0 hη hz).1
      have hG_diff : DifferentiableAt ℝ (fun w : Euc4 => Real.arctan (w 1 / w 0)) w0 := by
        have hp0_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => w 0) w0 :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt
        have hp1_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => w 1) w0 :=
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffAt
        exact (Real.contDiff_arctan.contDiffAt.comp w0 (hp1_cd.div hp0_cd hw0_cone.1.ne')).differentiableAt
          (by simp)
      have hGfγ_d : HasDerivAt (fun τ => Real.arctan ((sub24AngShrink ε η (γ τ)) 1 / (sub24AngShrink ε η (γ τ)) 0))
          (fderiv ℝ (fun w : Euc4 => Real.arctan (w 1 / w 0)) w0
            (fderiv ℝ (sub24AngShrink ε η) z (euc2ProdToEuc4 (WithLp.toLp 2 ![-z 1, z 0], 0)))) 0 := by
        have h1 : HasDerivAt (fun τ => sub24AngShrink ε η (γ τ))
            (fderiv ℝ (sub24AngShrink ε η) z (euc2ProdToEuc4 (WithLp.toLp 2 ![-z 1, z 0], 0))) 0 :=
          (by rw [hγ0]; exact hdiff.hasFDerivAt :
            HasFDerivAt (sub24AngShrink ε η) (fderiv ℝ (sub24AngShrink ε η) z) (γ 0)).comp_hasDerivAt 0 hγ_d
        exact (by rw [hγ0]; exact hG_diff.hasFDerivAt :
          HasFDerivAt (fun w : Euc4 => Real.arctan (w 1 / w 0))
            (fderiv ℝ (fun w : Euc4 => Real.arctan (w 1 / w 0)) w0)
            (sub24AngShrink ε η (γ 0))).comp_hasDerivAt 0 h1
      -- On a neighborhood of `τ = 0`, `G(f(γ τ)) = sub24AngMap1D ε η (t z) (θ + τ)`!
      have hev_G : (fun τ => Real.arctan ((sub24AngShrink ε η (γ τ)) 1 / (sub24AngShrink ε η (γ τ)) 0)) =ᶠ[𝓝 0]
          fun τ => sub24AngMap1D ε η (sub24RadWeight η z) (Real.arctan (z 1 / z 0) + τ) := by
        have hγ_cont : ContinuousAt γ 0 := hγ_d.continuousAt
        have hθ_lt : Real.arctan (z 1 / z 0) < Real.pi / 4 := by
          rw [← Real.arctan_one]; exact Real.arctan_strictMono ((div_lt_one hz.1).mpr hz.2.2)
        have hθ_pos : 0 < Real.arctan (z 1 / z 0) := Real.arctan_pos.mpr (div_pos hz.2.1 hz.1)
        set δτ : ℝ := min (Real.arctan (z 1 / z 0)) (Real.pi / 4 - Real.arctan (z 1 / z 0))
        have hδτ_pos : 0 < δτ := lt_min hθ_pos (by linarith)
        have hγ_cone_nhd : γ ⁻¹' sub24OpenCone ∈ 𝓝 (0 : ℝ) :=
          hγ_cont.preimage_mem_nhds (by rw [hγ0]; exact isOpen_sub24OpenCone.mem_nhds hz)
        filter_upwards [hγ_cone_nhd, Metric.ball_mem_nhds (0 : ℝ) hδτ_pos] with τ hτc hτb
        have hτ_abs : |τ| < δτ := by simpa [Real.dist_eq] using hτb
        have hθτ_b : 0 < Real.arctan (z 1 / z 0) + τ ∧ Real.arctan (z 1 / z 0) + τ < Real.pi / 4 := by
          have hb := abs_lt.mp hτ_abs
          exact ⟨by linarith [min_le_left (Real.arctan (z 1 / z 0)) (Real.pi / 4 - Real.arctan (z 1 / z 0))],
                 by linarith [min_le_right (Real.arctan (z 1 / z 0)) (Real.pi / 4 - Real.arctan (z 1 / z 0))]⟩
        have hrad : sub24RadWeight η (γ τ) = sub24RadWeight η z := by
          unfold sub24RadWeight γ
          have hf : ‖euc4FstCLM (euc2ProdToEuc4 (rotAngle2D τ (euc4FstCLM z), euc4SndCLM z))‖ = ‖euc4FstCLM z‖ := by
            change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_rotAngle2D]
          have hs : euc4SndCLM (euc2ProdToEuc4 (rotAngle2D τ (euc4FstCLM z), euc4SndCLM z)) = euc4SndCLM z := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _
            rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [hf, hs]
        have hγ_arc : Real.arctan ((γ τ) 1 / (γ τ) 0) = Real.arctan (z 1 / z 0) + τ := by
          have hrot : rotAngle2D τ (euc4FstCLM z) = ‖euc4FstCLM z‖ • rotAngle2D (Real.arctan (z 1 / z 0) + τ) torusBaseE0 := by
            have h := sub24_rotAngle_cone_eq (v := euc4FstCLM z) hz.1 hz.2.1 (Real.arctan (z 1 / z 0) + τ)
            simpa [euc4FstCLM, euc4ToEuc2Prod] using h
          have hr_pos : 0 < ‖euc4FstCLM z‖ := by
            have h := PiLp.norm_apply_le (euc4FstCLM z) (0 : Fin 2)
            have h0 : (euc4FstCLM z) 0 = z 0 := by simp [euc4FstCLM, euc4ToEuc2Prod]
            rw [h0, Real.norm_eq_abs, abs_of_pos hz.1] at h; linarith [hz.1]
          have h0 : (γ τ) 0 = ‖euc4FstCLM z‖ * Real.cos (Real.arctan (z 1 / z 0) + τ) := by
            have : (euc4FstCLM (γ τ)) 0 = (rotAngle2D τ (euc4FstCLM z)) 0 := by
              simp [γ, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
            rw [hrot] at this; simpa [euc4FstCLM, euc4ToEuc2Prod, rotAngle2D, torusBaseE0] using this
          have h1 : (γ τ) 1 = ‖euc4FstCLM z‖ * Real.sin (Real.arctan (z 1 / z 0) + τ) := by
            have : (euc4FstCLM (γ τ)) 1 = (rotAngle2D τ (euc4FstCLM z)) 1 := by
              simp [γ, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
            rw [hrot] at this; simpa [euc4FstCLM, euc4ToEuc2Prod, rotAngle2D, torusBaseE0] using this
          rw [h0, h1, mul_div_mul_left _ _ hr_pos.ne', ← Real.tan_eq_sin_div_cos]
          exact Real.arctan_tan (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
        rw [(sub24AngShrink_on_cone hε0 hε hη0 hη hτc).2, hrad, hγ_arc]
      have hmap_d : HasDerivAt (fun τ => sub24AngMap1D ε η (sub24RadWeight η z) (Real.arctan (z 1 / z 0) + τ))
          (deriv (sub24AngMap1D ε η (sub24RadWeight η z)) (Real.arctan (z 1 / z 0))) 0 := by
        have hcd1 : DifferentiableAt ℝ (sub24AngMap1D ε η (sub24RadWeight η z)) (Real.arctan (z 1 / z 0)) :=
          ((contDiff_sub24AngMap1D ε η).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
        have hadd : HasDerivAt (fun τ : ℝ => Real.arctan (z 1 / z 0) + τ) 1 0 :=
          (hasDerivAt_id (0 : ℝ)).const_add (Real.arctan (z 1 / z 0))
        have hd_at0 : HasDerivAt (sub24AngMap1D ε η (sub24RadWeight η z))
            (deriv (sub24AngMap1D ε η (sub24RadWeight η z)) (Real.arctan (z 1 / z 0)))
            (Real.arctan (z 1 / z 0) + 0) := by
          simpa only [add_zero] using hcd1.hasDerivAt
        have hcomp := hd_at0.comp 0 hadd
        rw [mul_one] at hcomp
        exact hcomp
      have hderiv_eq : fderiv ℝ (fun w : Euc4 => Real.arctan (w 1 / w 0)) w0
          (fderiv ℝ (sub24AngShrink ε η) z (euc2ProdToEuc4 (WithLp.toLp 2 ![-z 1, z 0], 0))) =
          deriv (sub24AngMap1D ε η (sub24RadWeight η z)) (Real.arctan (z 1 / z 0)) :=
        (hGfγ_d.congr_of_eventuallyEq hev_G.symm).unique hmap_d
      have htb := sub24RadWeight_bounds η z
      have hd_pos : 0 < deriv (sub24AngMap1D ε η (sub24RadWeight η z)) (Real.arctan (z 1 / z 0)) :=
        lt_of_lt_of_le (div_pos (by linarith [sub24_shiftDev_bounds.1])
          (by linarith [sub24_shiftDev_bounds.2.1, (sub24_shiftDev_eps_bounds hε0 hε).1]))
          (sub24AngMap1D_deriv_ge hε0 hε hη0 htb.1 htb.2)
      have hc_mul : c * deriv (sub24AngMap1D ε η (sub24RadWeight η z)) (Real.arctan (z 1 / z 0)) = 0 := by
        rw [← hderiv_eq]
        change c • (fderiv ℝ (fun w : Euc4 => Real.arctan (w 1 / w 0)) w0
          (fderiv ℝ (sub24AngShrink ε η) z (euc2ProdToEuc4 (WithLp.toLp 2 ![-z 1, z 0], 0)))) = 0
        rw [← map_smul, ← map_smul, ← hv_eq_c, hv, map_zero]
      have hc0 : c = 0 := (mul_eq_zero.mp hc_mul).resolve_right hd_pos.ne'
      rw [hv_eq_c, hc0, zero_smul]
    · -- Outside `sub24OpenCone`: `sub24AngShrink = id` on a neighborhood of `z`!
      have hK_cl : IsClosed {w : Euc4 | ‖euc4FstCLM w‖ ≥ 1 / 2 ∧
          0 ≤ w 0 ∧ w 0 / 200 ≤ w 1 ∧ w 1 ≤ w 0 / 2} :=
        (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter <|
          (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter <|
            (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.div_const 200)
                (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous).inter
              (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
                ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.div_const 2))
      have hz_not : z ∉ {w : Euc4 | ‖euc4FstCLM w‖ ≥ 1 / 2 ∧
          0 ≤ w 0 ∧ w 0 / 200 ≤ w 1 ∧ w 1 ≤ w 0 / 2} := by
        rintro ⟨hn, h0, h1, h2⟩
        have h0p : 0 < z 0 := by
          by_contra hle
          have heq0 : z 0 = 0 := le_antisymm (not_lt.mp hle) h0
          have heq1 : z 1 = 0 := le_antisymm (by linarith) (by linarith)
          have hsq : ‖euc4FstCLM z‖ ^ 2 = 0 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp [euc4FstCLM, euc4ToEuc2Prod, heq0, heq1]
          nlinarith
        exact hz ⟨h0p, by linarith, by linarith⟩
      have hev : sub24AngShrink ε η =ᶠ[𝓝 z] id := by
        filter_upwards [hK_cl.isOpen_compl.mem_nhds hz_not] with w hw_out
        by_cases hrw : sub24RadWeight η w = 0
        · exact sub24AngShrink_eq_self_of_radWeight_zero ε η hrw
        · apply sub24AngShrink_eq_self_outside_wedge hε0 hε hη0 hη
          rintro ⟨hwc, hlt⟩
          apply hw_out
          have hn1_sq : (63 / 64 : ℝ) ^ 2 - η < ‖euc4FstCLM w‖ ^ 2 := by
            by_contra hle; push Not at hle
            have h0 : sub24BumpWindow ((63 / 64 : ℝ) ^ 2) ((63 / 64 : ℝ) ^ 2) η (‖euc4FstCLM w‖ ^ 2) = 0 :=
              sub24BumpWindow_eq_zero_of_le hη0 hle
            exact hrw (by unfold sub24RadWeight; rw [h0, zero_mul])
          have hn1 : 1 / 2 ≤ ‖euc4FstCLM w‖ := by nlinarith [norm_nonneg (euc4FstCLM w)]
          have hR_lt : sub24_shiftDev ((1 + ε) / 8) + η < 7 / 128 := by
            linarith [(sub24_shiftDev_eps_bounds hε0 hε).2]
          have hθ_b := abs_le.mp hlt.le
          have hθ_lo : 1 / 128 < Real.arctan (w 1 / w 0) := by linarith
          have hθ_hi : Real.arctan (w 1 / w 0) < 1 / 4 := by linarith
          have htan_eq : w 1 / w 0 = Real.tan (Real.arctan (w 1 / w 0)) := (Real.tan_arctan _).symm
          have htan_lo : 1 / 200 ≤ w 1 / w 0 := by
            set θw := Real.arctan (w 1 / w 0)
            rw [htan_eq, Real.tan_eq_sin_div_cos, le_div_iff₀ (Real.cos_arctan_pos _)]
            have hθ_sq : θw ^ 2 ≤ 1 / 16 := by nlinarith
            have hθ_cube : θw ^ 3 ≤ θw / 16 := by nlinarith [show θw ^ 3 = θw ^ 2 * θw by ring]
            have hs := Real.sin_gt_sub_cube (x := θw) (by linarith)
            nlinarith [Real.cos_le_one θw]
          have htan_hi : w 1 / w 0 ≤ 1 / 2 := by
            rw [htan_eq, Real.tan_eq_sin_div_cos, div_le_iff₀ (Real.cos_arctan_pos _)]
            have hcos_ge : 1 - (1 / 4 : ℝ) ^ 2 / 2 ≤ Real.cos (Real.arctan (w 1 / w 0)) := by
              have h := Real.one_sub_sq_div_two_le_cos (x := Real.arctan (w 1 / w 0))
              nlinarith
            have hsin_lt : Real.sin (Real.arctan (w 1 / w 0)) < 1 / 4 :=
              (Real.sin_lt (by linarith)).trans hθ_hi
            nlinarith
          exact ⟨hn1, hwc.1.le, by rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 200)]; have := (le_div_iff₀ hwc.1).mp htan_lo; linarith,
            by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]; have := (div_le_iff₀ hwc.1).mp htan_hi; linarith⟩
      rw [hev.fderiv_eq, fderiv_id] at hv
      simpa using hv
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Upgrades `sub24AngShrink ε η` to a `SmoothEucDiffeo 4` and takes its inverse
`sub24AngSlideDiffeo ε η := (sub24AngShrinkDiffeo ε η).symm`. -/
def sub24AngShrinkDiffeo {ε η : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 16) (hη0 : 0 < η) (hη : η ≤ 1 / 256) :
    SmoothEucDiffeo 4 :=
  let e : Euc4 ≃ Euc4 := Equiv.ofBijective (sub24AngShrink ε η) (sub24AngShrink_bijective hε0 hε hη0 hη)
  { toEquiv := e
    contDiff_toFun := contDiff_sub24AngShrink hε0 hε hη0 hη
    contDiff_invFun := by
      rw [contDiff_iff_contDiffAt]; intro y
      set x := e.symm y
      have hcd_x : ContDiffAt ℝ ∞ (sub24AngShrink ε η) x :=
        (contDiff_sub24AngShrink hε0 hε hη0 hη).contDiffAt
      have hbij := sub24AngShrink_bijective_fderiv hε0 hε hη0 hη x
      let Lx : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (sub24AngShrink ε η) x)
        (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
      have hstr_x : HasStrictFDerivAt (sub24AngShrink ε η) (Lx : Euc4 →L[ℝ] Euc4) x :=
        hcd_x.hasStrictFDerivAt_fderiv (by simp)
      let loc_x := hstr_x.toOpenPartialHomeomorph (sub24AngShrink ε η)
      have hxy : sub24AngShrink ε η x = y := e.apply_symm_apply y
      have hinv_x : ContDiffAt ℝ ∞ loc_x.symm y := by
        rw [← hxy]; exact hcd_x.to_localInverse hstr_x.hasFDerivAt (by simp)
      have hev_sym : (e.symm : Euc4 → Euc4) =ᶠ[𝓝 y] loc_x.symm := by
        have hsrc_x : x ∈ loc_x.source := hstr_x.mem_toOpenPartialHomeomorph_source
        have htgt_x : y ∈ loc_x.target := hxy ▸ loc_x.map_source hsrc_x
        filter_upwards [loc_x.open_target.mem_nhds htgt_x] with y' hy'
        exact e.injective ((e.apply_symm_apply y').trans (loc_x.right_inv hy').symm)
      exact hinv_x.congr_of_eventuallyEq hev_sym }

/-- The `b_B`-avoiding smooth angular slide diffeomorphism on `Euc4` (`(sub24AngShrinkDiffeo).symm`). -/
def sub24AngSlideDiffeo {ε η : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 16) (hη0 : 0 < η) (hη : η ≤ 1 / 256) :
    SmoothEucDiffeo 4 :=
  (sub24AngShrinkDiffeo hε0 hε hη0 hη).symm

lemma sub24AngSlide_fst_norm {ε η : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 16) (hη0 : 0 < η) (hη : η ≤ 1 / 256) (z : Euc4) :
    ‖euc4FstCLM ((sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z)‖ = ‖euc4FstCLM z‖ := by
  set w := (sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z
  have hback : sub24AngShrink ε η w = z := (sub24AngShrinkDiffeo hε0 hε hη0 hη).toEquiv.apply_symm_apply z
  rw [← hback, sub24AngShrink_fst_norm]

lemma sub24AngSlide_snd {ε η : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 16) (hη0 : 0 < η) (hη : η ≤ 1 / 256) (z : Euc4) :
    euc4SndCLM ((sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z) = euc4SndCLM z := by
  set w := (sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z
  have hback : sub24AngShrink ε η w = z := (sub24AngShrinkDiffeo hε0 hε hη0 hη).toEquiv.apply_symm_apply z
  rw [← hback, sub24AngShrink_snd]

lemma sub24AngSlide_norm {ε η : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 16) (hη0 : 0 < η) (hη : η ≤ 1 / 256) (z : Euc4) :
    ‖(sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z‖ = ‖z‖ := by
  have hsq : ‖(sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [v0_euc4_norm_sq_split, v0_euc4_norm_sq_split,
      sub24AngSlide_fst_norm hε0 hε hη0 hη z, sub24AngSlide_snd hε0 hε hη0 hη z]
  nlinarith [norm_nonneg ((sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z), norm_nonneg z]

lemma sub24AngSlide_eq_self_of_shrink_eq_self {ε η : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 16) (hη0 : 0 < η) (hη : η ≤ 1 / 256)
    {z : Euc4} (hz : sub24AngShrink ε η z = z) :
    (sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z = z :=
  (sub24AngShrinkDiffeo hε0 hε hη0 hη).toEquiv.symm_apply_eq.mpr hz.symm

lemma sub24AngSlide_eq_self_of_radWeight_zero {ε η : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 16) (hη0 : 0 < η) (hη : η ≤ 1 / 256)
    {z : Euc4} (h0 : sub24RadWeight η z = 0) :
    (sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z = z :=
  sub24AngSlide_eq_self_of_shrink_eq_self hε0 hε hη0 hη (sub24AngShrink_eq_self_of_radWeight_zero ε η h0)

lemma sub24AngSlide_eq_self_of_snd_eq_one {ε η : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 16) (hη0 : 0 < η) (hη : η ≤ 1 / 256)
    {z : Euc4} (hs : ‖euc4SndCLM z‖ = 1) :
    (sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z = z := by
  refine sub24AngSlide_eq_self_of_radWeight_zero hε0 hε hη0 hη ?_
  unfold sub24RadWeight
  have h2 : sub24BumpWindow ((503 / 512 : ℝ) ^ 2) ((8081 / 8192 : ℝ) ^ 2) η (‖euc4SndCLM z‖ ^ 2) = 0 := by
    rw [hs, one_pow]
    exact sub24BumpWindow_eq_zero_of_ge hη0 (by norm_num; linarith)
  rw [h2, mul_zero]

lemma sub24AngSlide_eq_self_of_whitneyQuarter {ε η : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 16) (hη0 : 0 < η) (hη : η ≤ 1 / 256)
    {z : Euc4} (hz : z ∈ DiffTop.ModelWhitneyQuarter) :
    (sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z = z :=
  sub24AngSlide_eq_self_of_shrink_eq_self hε0 hε hη0 hη <|
    sub24AngShrink_eq_self_outside_wedge hε0 hε hη0 hη fun h => (hz.2.1 ▸ h.1.2.1).false

lemma sub24AngSlide_eq_self_of_norm_ge2 {ε η : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 16) (hη0 : 0 < η) (hη : η ≤ 1 / 256)
    {z : Euc4} (hz : 2 ≤ ‖z‖) :
    (sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z = z := by
  refine sub24AngSlide_eq_self_of_radWeight_zero hε0 hε hη0 hη ?_
  have hsq : 4 ≤ ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
    rw [← v0_euc4_norm_sq_split]; nlinarith
  unfold sub24RadWeight
  rcases le_or_gt 2 (‖euc4FstCLM z‖ ^ 2) with h1 | h1
  · have hb1 : sub24BumpWindow ((63 / 64 : ℝ) ^ 2) ((63 / 64 : ℝ) ^ 2) η (‖euc4FstCLM z‖ ^ 2) = 0 :=
      sub24BumpWindow_eq_zero_of_ge hη0 (by norm_num; linarith)
    rw [hb1, zero_mul]
  · have hb2 : sub24BumpWindow ((503 / 512 : ℝ) ^ 2) ((8081 / 8192 : ℝ) ^ 2) η (‖euc4SndCLM z‖ ^ 2) = 0 :=
      sub24BumpWindow_eq_zero_of_ge hη0 (by norm_num; linarith)
    rw [hb2, mul_zero]

/-- **Core algebraic separation of `sub24AngSlideDiffeo` from `b_B`!**
For EVERY point `z` of `v0ModelExactNeck` OR the contraction-offset outer slab
`{swarmModelMeridianB.framing (u, swarmContractionOffset s) | 1/2 ≤ ‖u‖}`,
`sub24AngSlideDiffeo z ∉ swarmModelMeridianB.framing '' attachingRegion`! -/
theorem sub24AngSlide_neckAndContractionSlab_disj_bdyB {ε η : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 16) (hη0 : 0 < η) (hη : η ≤ 1 / 256)
    {z : Euc4}
    (hz : z ∈ v0ModelExactNeck ∨
      ∃ (s : Bool) (u : ClosedD2), (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ ∧
        z = swarmModelMeridianB.framing (u, swarmContractionOffset s)) :
    (sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z ∉
      swarmModelMeridianB.framing '' (Subtype.val '' (Set.univ : Set attachingRegion)) := by
  rintro ⟨_, ⟨p, -, rfl⟩, hEq⟩
  set w := swarmModelMeridianB.framing p.1
  have hback : sub24AngShrink ε η w = z := by
    rw [hEq]; exact (sub24AngShrinkDiffeo hε0 hε hη0 hη).toEquiv.apply_symm_apply z
  obtain ⟨hw_r1_lo, hw_r1_hi, hw_r2_lo, hw_r2_hi, hw0, hw1, hw_lt, hw_dev⟩ := sub24_meridianB_bdy_bounds p
  have hz_r2_eq : ‖euc4SndCLM z‖ = ‖euc4SndCLM w‖ := by rw [← hback, sub24AngShrink_snd]
  have hz_r1_eq : ‖euc4FstCLM z‖ = ‖euc4FstCLM w‖ := by rw [← hback, sub24AngShrink_fst_norm]
  -- Extract `‖euc4FstCLM z‖ = 63/64`, `z ∈ sub24OpenCone`, and `sub24_shiftDev (1/16) ≤ |arctan (z 1 / z 0) - 1/16|`!
  have hz_props : ‖euc4FstCLM z‖ = 63 / 64 ∧ z ∈ sub24OpenCone ∧
      sub24_shiftDev (1 / 16) ≤ |Real.arctan (z 1 / z 0) - 1 / 16| := by
    rcases hz with ⟨u, hu, rfl⟩ | ⟨s, u, hu_ge, rfl⟩
    · obtain ⟨hr1, -, hz0, hz1, hzlt, hlo, -⟩ :=
        sub24_exactNeck_angle_of_snd_le hu (by rw [hz_r2_eq]; exact hw_r2_hi)
      exact ⟨hr1, ⟨hz0, hz1, hzlt⟩, hlo⟩
    · set p_h : StandardHandle := (u, swarmContractionOffset s)
      have hp_w1 : (p_h.2 : Euc 2) 1 = 0 := by cases s <;> simp [p_h, swarmContractionOffset]
      have hr1 := SwarmV5.swarm_round2Prod_modelMeridianB_w1Zero_fst_norm p_h hp_w1
      have hfst : euc4FstCLM (swarmModelMeridianB.framing p_h) =
          (63 / 64 : ℝ) • rotAngle2D (swarmShiftAngle (if s then 1 / 16 else -(1 / 16))) torusBaseE0 := by
        change euc4FstCLM (swarmMeridianBExt (handleToEuc4 p_h)) = _
        unfold swarmMeridianBExt
        cases s <;>
          simp [p_h, swarmContractionOffset, handleToEuc4, euc4FstCLM, euc4SndCLM,
            euc4ToEuc2Prod_euc2ProdToEuc4] <;> norm_num
      have hsb := sub24_shiftDev_bounds
      have hθ0 : 0 < swarmShiftAngle (if s then (1 / 16 : ℝ) else -(1 / 16)) := by
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hneg : swarmShiftAngle (-(1 / 16)) - 1 / 16 = -(swarmShiftAngle (1 / 16) - 1 / 16) :=
            sub24_shiftDev_neg (1 / 16)
          have hlt : swarmShiftAngle (1 / 16) - 1 / 16 < 1 / 32 := hsb.2.2.2.trans hsb.2.2.1
          linarith
        · simp only [↓reduceIte]
          have hgt : (1 / 128 : ℝ) < swarmShiftAngle (1 / 16) - 1 / 16 := hsb.1
          linarith
      have hθ1 : swarmShiftAngle (if s then (1 / 16 : ℝ) else -(1 / 16)) < 1 / 4 := by
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hneg : swarmShiftAngle (-(1 / 16)) - 1 / 16 = -(swarmShiftAngle (1 / 16) - 1 / 16) :=
            sub24_shiftDev_neg (1 / 16)
          have hgt : (1 / 128 : ℝ) < swarmShiftAngle (1 / 16) - 1 / 16 := hsb.1
          linarith
        · simp only [↓reduceIte]
          have hlt : swarmShiftAngle (1 / 16) - 1 / 16 < 1 / 32 := hsb.2.2.2.trans hsb.2.2.1
          linarith
      have hq := sub24_rotBase_firstQuad_arctan (by norm_num : (0 : ℝ) < 63 / 64) hθ0 hθ1
      have hz0 : (swarmModelMeridianB.framing p_h) 0 =
          ((63 / 64 : ℝ) • rotAngle2D (swarmShiftAngle (if s then 1 / 16 else -(1 / 16))) torusBaseE0) 0 := by
        have := congrArg (fun v : Euc 2 => v 0) hfst; simpa [euc4FstCLM, euc4ToEuc2Prod] using this
      have hz1 : (swarmModelMeridianB.framing p_h) 1 =
          ((63 / 64 : ℝ) • rotAngle2D (swarmShiftAngle (if s then 1 / 16 else -(1 / 16))) torusBaseE0) 1 := by
        have := congrArg (fun v : Euc 2 => v 1) hfst; simpa [euc4FstCLM, euc4ToEuc2Prod] using this
      refine ⟨hr1, ⟨by rw [hz0]; exact hq.1, by rw [hz1]; exact hq.2.1, by rw [hz0, hz1]; exact hq.2.2.1⟩, ?_⟩
      rw [hz0, hz1, hq.2.2.2]
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte]
        change sub24_shiftDev (1 / 16) ≤ |sub24_shiftDev (-(1 / 16))|
        rw [sub24_shiftDev_neg, abs_neg, abs_of_pos (by linarith)]
      · simp only [↓reduceIte]
        change sub24_shiftDev (1 / 16) ≤ |sub24_shiftDev (1 / 16)|
        rw [abs_of_pos (by linarith)]
  -- Since `‖euc4FstCLM w‖ = ‖euc4FstCLM z‖ = 63/64` and `‖euc4SndCLM w‖ ∈ [503/512, 8081/8192]`,
  -- we have `sub24RadWeight η w = 1`!
  have hrw_one : sub24RadWeight η w = 1 := by
    unfold sub24RadWeight
    have hw_r1_63 : ‖euc4FstCLM w‖ = 63 / 64 := hz_r1_eq.symm.trans hz_props.1
    rw [hw_r1_63, sub24BumpWindow_eq_one hη0 le_rfl le_rfl, one_mul]
    exact sub24BumpWindow_eq_one hη0 (by nlinarith) (by nlinarith)
  -- Since `|arctan (w 1 / w 0) - 1/16| ≤ sub24_shiftDev (1/8) < a_out`, we have `sub24AngChi = 1`,
  -- so `sub24AngMap1D ε η 1 (arctan (w 1 / w 0)) - 1/16 = μ * (arctan (w 1 / w 0) - 1/16)`,
  -- whose absolute value is `≤ μ * sub24_shiftDev (1/8) < sub24_shiftDev (1/16)`! Contradiction!
  have hw_cone : w ∈ sub24OpenCone := ⟨hw0, hw1, hw_lt⟩
  have harc_z : Real.arctan (z 1 / z 0) = sub24AngMap1D ε η 1 (Real.arctan (w 1 / w 0)) := by
    rw [← hback, (sub24AngShrink_on_cone hε0 hε hη0 hη hw_cone).2, hrw_one]
  set a_in := sub24_shiftDev (1 / 16)
  set a_out := sub24_shiftDev ((1 + ε) / 8)
  have hsb := sub24_shiftDev_bounds
  have heb := sub24_shiftDev_eps_bounds hε0 hε
  have ha_out_pos : 0 < a_out := by linarith
  have hchi1 : sub24AngChi a_out η ((Real.arctan (w 1 / w 0) - 1 / 16) ^ 2) = 1 := by
    apply sub24AngChi_eq_one ha_out_pos hη0
    rw [← sq_abs]
    have hlt : |Real.arctan (w 1 / w 0) - 1 / 16| ≤ a_out := hw_dev.trans heb.1.le
    nlinarith [abs_nonneg (Real.arctan (w 1 / w 0) - 1 / 16)]
  have hdev_z : |Real.arctan (z 1 / z 0) - 1 / 16| = (a_in / a_out) * |Real.arctan (w 1 / w 0) - 1 / 16| := by
    rw [harc_z]
    unfold sub24AngMap1D
    dsimp only
    rw [show sub24_shiftDev (1 / 16) = a_in from rfl, show sub24_shiftDev ((1 + ε) / 8) = a_out from rfl,
      hchi1]
    have hsimp : 1 / 16 + (Real.arctan (w 1 / w 0) - 1 / 16) * (1 - 1 * (1 - a_in / a_out) * 1) - 1 / 16 =
        (a_in / a_out) * (Real.arctan (w 1 / w 0) - 1 / 16) := by ring
    rw [hsimp, abs_mul, abs_of_pos (div_pos (by linarith) ha_out_pos)]
  have hlt_strict : (a_in / a_out) * |Real.arctan (w 1 / w 0) - 1 / 16| < a_in := by
    calc (a_in / a_out) * |Real.arctan (w 1 / w 0) - 1 / 16|
        ≤ (a_in / a_out) * sub24_shiftDev (1 / 8) :=
          mul_le_mul_of_nonneg_left hw_dev (div_pos (by linarith) ha_out_pos).le
      _ < (a_in / a_out) * a_out :=
          mul_lt_mul_of_pos_left heb.1 (div_pos (by linarith) ha_out_pos)
      _ = a_in := div_mul_cancel₀ a_in ha_out_pos.ne'
  linarith [hz_props.2.2]

/-- **Support Shrinking Lemma**: for ANY closed set `Z_euc ⊆ Euc4` disjoint from `sub24_Ksup_model`,
there exist `0 < ε ≤ 1/16` and `0 < η ≤ 1/256` such that `sub24AngSlideDiffeo` fixes EVERY point of
`Z_euc` identically! -/
theorem sub24_exists_angSlide_params_fixing_closed
    {Z_euc : Set Euc4} (hZ_cl : IsClosed Z_euc) (hZ_disj : Disjoint sub24_Ksup_model Z_euc) :
    ∃ (ε η : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 16) (hη0 : 0 < η) (hη : η ≤ 1 / 256),
      ∀ z ∈ Z_euc, (sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z = z := by
  -- Define decreasing compact sets `B_n` (`n : ℕ`, `ε = 1/(16*(n+1))`, `η = 1/(256*(n+1))`) containing
  -- the entire support of `sub24AngShrink ε η`, whose intersection is `sub24_Ksup_model`!
  let B (n : ℕ) : Set Euc4 :=
    let ε := (1 : ℝ) / (16 * (n + 1 : ℕ))
    let η := (1 : ℝ) / (256 * (n + 1 : ℕ))
    {z : Euc4 |
      (63 / 64 : ℝ) ^ 2 - η ≤ ‖euc4FstCLM z‖ ^ 2 ∧ ‖euc4FstCLM z‖ ^ 2 ≤ (63 / 64 : ℝ) ^ 2 + η ∧
      (503 / 512 : ℝ) ^ 2 - η ≤ ‖euc4SndCLM z‖ ^ 2 ∧ ‖euc4SndCLM z‖ ^ 2 ≤ (8081 / 8192 : ℝ) ^ 2 + η ∧
      0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 1 ≤ z 0 ∧
      |Real.arctan (z 1 / z 0) - 1 / 16| ≤ sub24_shiftDev ((1 + ε) / 8) + η}
  have hB_cpt : ∀ n : ℕ, IsCompact (B n) := fun n => by
    have hη_le : (1 : ℝ) / (256 * (n + 1 : ℕ)) ≤ 1 / 256 := by
      have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have hsub : B n ⊆ Metric.closedBall (0 : Euc4) 2 := by
      intro z hz; rw [mem_closedBall_zero_iff]
      have hsq : ‖z‖ ^ 2 ≤ 4 := by
        rw [v0_euc4_norm_sq_split]; nlinarith [hz.2.1, hz.2.2.2.1]
      nlinarith [norm_nonneg z]
    have hcl : IsClosed (B n) := by
      rw [← isSeqClosed_iff_isClosed]; intro u x hu hlim
      set εn : ℝ := (1 : ℝ) / (16 * (n + 1 : ℕ))
      set ηn : ℝ := (1 : ℝ) / (256 * (n + 1 : ℕ))
      have h1 : IsClosed {w : Euc4 | (63 / 64 : ℝ) ^ 2 - ηn ≤ ‖euc4FstCLM w‖ ^ 2} :=
        isClosed_le continuous_const (euc4FstCLM.continuous.norm.pow 2)
      have h2 : IsClosed {w : Euc4 | ‖euc4FstCLM w‖ ^ 2 ≤ (63 / 64 : ℝ) ^ 2 + ηn} :=
        isClosed_le (euc4FstCLM.continuous.norm.pow 2) continuous_const
      have h3 : IsClosed {w : Euc4 | (503 / 512 : ℝ) ^ 2 - ηn ≤ ‖euc4SndCLM w‖ ^ 2} :=
        isClosed_le continuous_const (euc4SndCLM.continuous.norm.pow 2)
      have h4 : IsClosed {w : Euc4 | ‖euc4SndCLM w‖ ^ 2 ≤ (8081 / 8192 : ℝ) ^ 2 + ηn} :=
        isClosed_le (euc4SndCLM.continuous.norm.pow 2) continuous_const
      have h5 : IsClosed {w : Euc4 | (0 : ℝ) ≤ w 0} :=
        isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
      have h6 : IsClosed {w : Euc4 | (0 : ℝ) ≤ w 1} :=
        isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
      have h7 : IsClosed {w : Euc4 | w 1 ≤ w 0} :=
        isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
      have hx1 : (63 / 64 : ℝ) ^ 2 - ηn ≤ ‖euc4FstCLM x‖ ^ 2 := h1.isSeqClosed (fun k => (hu k).1) hlim
      have hx2 : ‖euc4FstCLM x‖ ^ 2 ≤ (63 / 64 : ℝ) ^ 2 + ηn := h2.isSeqClosed (fun k => (hu k).2.1) hlim
      have hx3 : (503 / 512 : ℝ) ^ 2 - ηn ≤ ‖euc4SndCLM x‖ ^ 2 := h3.isSeqClosed (fun k => (hu k).2.2.1) hlim
      have hx4 : ‖euc4SndCLM x‖ ^ 2 ≤ (8081 / 8192 : ℝ) ^ 2 + ηn := h4.isSeqClosed (fun k => (hu k).2.2.2.1) hlim
      have hx5 : 0 ≤ x 0 := h5.isSeqClosed (fun k => (hu k).2.2.2.2.1) hlim
      have hx6 : 0 ≤ x 1 := h6.isSeqClosed (fun k => (hu k).2.2.2.2.2.1) hlim
      have hx7 : x 1 ≤ x 0 := h7.isSeqClosed (fun k => (hu k).2.2.2.2.2.2.1) hlim
      have hx0_pos : 0 < x 0 := by
        by_contra hle
        have h0 : x 0 = 0 := le_antisymm (not_lt.mp hle) hx5
        have h1' : x 1 = 0 := le_antisymm (h0 ▸ hx7) hx6
        have hsq : ‖euc4FstCLM x‖ ^ 2 = 0 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [euc4FstCLM, euc4ToEuc2Prod, h0, h1']
        have hηn_le : ηn ≤ 1 / 256 := hη_le
        nlinarith
      have hcont : ContinuousAt (fun z : Euc4 => |Real.arctan (z 1 / z 0) - 1 / 16|) x :=
        ((Real.continuous_arctan.continuousAt.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.continuousAt.div
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.continuousAt hx0_pos.ne')).sub
          continuousAt_const).abs
      have hx8 : |Real.arctan (x 1 / x 0) - 1 / 16| ≤ sub24_shiftDev ((1 + εn) / 8) + ηn :=
        le_of_tendsto (hcont.tendsto.comp hlim) (Eventually.of_forall fun k => (hu k).2.2.2.2.2.2.2)
      exact ⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8⟩
    exact (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hcl hsub
  have hB_anti : Antitone B := by
    intro m n hmn z hz
    have hmn' : (m + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hmn
    have hη_le : (1 : ℝ) / (256 * (n + 1 : ℕ)) ≤ (1 : ℝ) / (256 * (m + 1 : ℕ)) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; linarith)
    have hε_le : (1 : ℝ) / (16 * (n + 1 : ℕ)) ≤ (1 : ℝ) / (16 * (m + 1 : ℕ)) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; linarith)
    have hdev_le : sub24_shiftDev ((1 + (1 : ℝ) / (16 * (n + 1 : ℕ))) / 8) ≤
        sub24_shiftDev ((1 + (1 : ℝ) / (16 * (m + 1 : ℕ))) / 8) :=
      sub24_shiftDev_strictMono.monotone (by linarith)
    exact ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2.1], by linarith [hz.2.2.2.1],
      hz.2.2.2.2.1, hz.2.2.2.2.2.1, hz.2.2.2.2.2.2.1, by linarith [hz.2.2.2.2.2.2.2]⟩
  -- If `B n ∩ Z_euc` were nonempty for all `n`, Cantor's intersection gives `z ∈ (⋂ n, B n) ∩ Z_euc ⊆ sub24_Ksup_model ∩ Z_euc`!
  have h_exists_n : ∃ n : ℕ, Disjoint (B n) Z_euc := by
    by_contra hall
    push Not at hall
    have hne : ∀ n : ℕ, (B n ∩ Z_euc).Nonempty := fun n => Set.not_disjoint_iff_nonempty_inter.mp (hall n)
    have hne_inter := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => B n ∩ Z_euc)
      (fun n => Set.inter_subset_inter_left Z_euc (hB_anti (Nat.le_succ n)))
      hne ((hB_cpt 0).inter_right hZ_cl) (fun n => (hB_cpt n).isClosed.inter hZ_cl)
    obtain ⟨z, hz_iInter⟩ := hne_inter
    have hz_all : ∀ n : ℕ, z ∈ B n := fun n => (Set.mem_iInter.mp hz_iInter n).1
    have hz_Z : z ∈ Z_euc := (Set.mem_iInter.mp hz_iInter 0).2
    have hη_t0 : Tendsto (fun n : ℕ => (1 : ℝ) / (256 * (n + 1 : ℕ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * (256 : ℝ)⁻¹) atTop (𝓝 (0 * (256 : ℝ)⁻¹)) :=
        ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).inv_tendsto_atTop).mul
          tendsto_const_nhds
      rw [zero_mul] at h1
      refine h1.congr fun n => ?_; push_cast; field_simp
    have hε_t0 : Tendsto (fun n : ℕ => (1 : ℝ) / (16 * (n + 1 : ℕ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * (16 : ℝ)⁻¹) atTop (𝓝 (0 * (16 : ℝ)⁻¹)) :=
        ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).inv_tendsto_atTop).mul
          tendsto_const_nhds
      rw [zero_mul] at h1
      refine h1.congr fun n => ?_; push_cast; field_simp
    have hr1_sq : ‖euc4FstCLM z‖ ^ 2 = (63 / 64 : ℝ) ^ 2 :=
      le_antisymm
        (ge_of_tendsto' (by simpa using (tendsto_const_nhds (x := (63 / 64 : ℝ) ^ 2)).add hη_t0)
          (fun n => (hz_all n).2.1))
        (le_of_tendsto' (by simpa using (tendsto_const_nhds (x := (63 / 64 : ℝ) ^ 2)).sub hη_t0)
          (fun n => (hz_all n).1))
    have hr1 : ‖euc4FstCLM z‖ = 63 / 64 := by nlinarith [norm_nonneg (euc4FstCLM z)]
    have hr2_lo_sq : (503 / 512 : ℝ) ^ 2 ≤ ‖euc4SndCLM z‖ ^ 2 :=
      le_of_tendsto' (by simpa using (tendsto_const_nhds (x := (503 / 512 : ℝ) ^ 2)).sub hη_t0)
        (fun n => (hz_all n).2.2.1)
    have hr2_hi_sq : ‖euc4SndCLM z‖ ^ 2 ≤ (8081 / 8192 : ℝ) ^ 2 :=
      ge_of_tendsto' (by simpa using (tendsto_const_nhds (x := (8081 / 8192 : ℝ) ^ 2)).add hη_t0)
        (fun n => (hz_all n).2.2.2.1)
    have hr2_lo : 503 / 512 ≤ ‖euc4SndCLM z‖ := by nlinarith [norm_nonneg (euc4SndCLM z)]
    have hr2_hi : ‖euc4SndCLM z‖ ≤ 8081 / 8192 := by nlinarith [norm_nonneg (euc4SndCLM z)]
    have hdev_cont : Continuous sub24_shiftDev := contDiff_swarmShiftAngle.continuous.sub continuous_const
    have hdev_lim : Tendsto (fun n : ℕ => sub24_shiftDev ((1 + (1 : ℝ) / (16 * (n + 1 : ℕ))) / 8) +
        (1 : ℝ) / (256 * (n + 1 : ℕ))) atTop (𝓝 (sub24_shiftDev (1 / 8))) := by
      have harg : Tendsto (fun n : ℕ => (1 + (1 : ℝ) / (16 * (n + 1 : ℕ))) / 8) atTop (𝓝 (1 / 8)) := by
        simpa [add_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).add hε_t0).div_const 8
      simpa [add_zero] using (hdev_cont.continuousAt.tendsto.comp harg).add hη_t0
    have hdev_le : |Real.arctan (z 1 / z 0) - 1 / 16| ≤ sub24_shiftDev (1 / 8) :=
      ge_of_tendsto' hdev_lim (fun n => (hz_all n).2.2.2.2.2.2.2)
    have hz_K : z ∈ sub24_Ksup_model :=
      ⟨hr1, hr2_lo, hr2_hi, (hz_all 0).2.2.2.2.1, (hz_all 0).2.2.2.2.2.1,
        (hz_all 0).2.2.2.2.2.2.1, hdev_le⟩
    exact Set.disjoint_left.mp hZ_disj hz_K hz_Z
  obtain ⟨n, hn_disj⟩ := h_exists_n
  set ε : ℝ := (1 : ℝ) / (16 * (n + 1 : ℕ))
  set η : ℝ := (1 : ℝ) / (256 * (n + 1 : ℕ))
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  have hε0 : 0 < ε := by positivity
  have hε : ε ≤ 1 / 16 := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have hη0 : 0 < η := by positivity
  have hη : η ≤ 1 / 256 := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  refine ⟨ε, η, hε0, hε, hη0, hη, fun z hzZ => ?_⟩
  apply sub24AngSlide_eq_self_of_shrink_eq_self hε0 hε hη0 hη
  by_cases hrw : sub24RadWeight η z = 0
  · exact sub24AngShrink_eq_self_of_radWeight_zero ε η hrw
  · apply sub24AngShrink_eq_self_outside_wedge hε0 hε hη0 hη
    rintro ⟨hzc, hlt⟩
    apply Set.disjoint_right.mp hn_disj hzZ
    have hr1_lo : (63 / 64 : ℝ) ^ 2 - η ≤ ‖euc4FstCLM z‖ ^ 2 := by
      by_contra h; push Not at h
      exact hrw (by unfold sub24RadWeight; rw [sub24BumpWindow_eq_zero_of_le hη0 h.le, zero_mul])
    have hr1_hi : ‖euc4FstCLM z‖ ^ 2 ≤ (63 / 64 : ℝ) ^ 2 + η := by
      by_contra h; push Not at h
      exact hrw (by unfold sub24RadWeight; rw [sub24BumpWindow_eq_zero_of_ge hη0 h.le, zero_mul])
    have hr2_lo : (503 / 512 : ℝ) ^ 2 - η ≤ ‖euc4SndCLM z‖ ^ 2 := by
      by_contra h; push Not at h
      exact hrw (by unfold sub24RadWeight; rw [sub24BumpWindow_eq_zero_of_le hη0 h.le, mul_zero])
    have hr2_hi : ‖euc4SndCLM z‖ ^ 2 ≤ (8081 / 8192 : ℝ) ^ 2 + η := by
      by_contra h; push Not at h
      exact hrw (by unfold sub24RadWeight; rw [sub24BumpWindow_eq_zero_of_ge hη0 h.le, mul_zero])
    exact ⟨hr1_lo, hr1_hi, hr2_lo, hr2_hi, hzc.1.le, hzc.2.1.le, hzc.2.2.le, hlt.le⟩

/-- Lift `sub24AngSlideDiffeo` through `C : SmoothChart4D M K` (`4 * C.scale < C.radius`) to a global
`SmoothDiffeo4D M` fixing `M \ C.scaledEmbed '' closedBall 0 2` and preserving `C.imgBall`. -/
theorem sub24ChartAngSlide_exists
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}
    (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {ε η : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 16) (hη0 : 0 < η) (hη : η ≤ 1 / 256) :
    ∃ Φ : SmoothDiffeo4D M,
      (∀ z ∈ Metric.closedBall (0 : Euc4) 3,
        Φ (C.scaledEmbed z) = C.scaledEmbed ((sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z)) ∧
      (∀ x : M, x ∉ C.scaledEmbed '' Metric.ball (0 : Euc4) 3 → Φ x = x) ∧
      (∀ x ∈ C.imgBall, Φ x ∈ C.imgBall) := by
  let ch := OpenChart4D_A4.ofSmoothChart4D C hR
  have hΦ_inj : Set.InjOn C.scaledEmbed (Metric.ball (0 : Euc4) 4) :=
    (C.scaledEmbed_injOn hR.le).mono Metric.ball_subset_closedBall
  have hψ_id : ∀ z : Euc4, z ∉ Metric.ball (0 : Euc4) 3 →
      (sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z = z := fun z hz => by
    have hge : (3 : ℝ) ≤ ‖z‖ := le_of_not_gt (by simpa [mem_ball_zero_iff] using hz)
    exact sub24AngSlide_eq_self_of_norm_ge2 hε0 hε hη0 hη (by linarith)
  obtain ⟨Φ, hΦ_K, hΦ_out, -⟩ :=
    SwarmV5.exists_smoothDiffeo4D_of_compact_supported (Φ := C.scaledEmbed)
      Metric.isOpen_ball Metric.isOpen_ball
      (isCompact_closedBall (0 : Euc4) 3) Metric.ball_subset_closedBall
      (Metric.closedBall_subset_ball (by norm_num : (3 : ℝ) < 4))
      ch.smooth_on ch.regular hΦ_inj (sub24AngSlideDiffeo hε0 hε hη0 hη) hψ_id
  refine ⟨Φ, hΦ_K, hΦ_out, fun x hx => ?_⟩
  by_cases h3 : x ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) 3
  · rcases h3 with ⟨z, hz, rfl⟩
    rw [hΦ_K z (Metric.ball_subset_closedBall hz)]
    refine C.scaledEmbed_subset_imgBall hR.le ⟨_, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, sub24AngSlide_norm hε0 hε hη0 hη z]
    exact (mem_ball_zero_iff.mp hz).le.trans (by norm_num)
  · rwa [hΦ_out x h3]

end Sub24AngSlideDiffeo

#print axioms sub24_meridianB_bdy_bounds
#print axioms sub24_exactNeck_angle_of_snd_le
#print axioms sub24_Ksup_subset_modelBody_union_outerSlab
#print axioms sub24AngSlide_neckAndContractionSlab_disj_bdyB
#print axioms sub24_exists_angSlide_params_fixing_closed
#print axioms sub24ChartAngSlide_exists

end Poincare4DModern.Core
