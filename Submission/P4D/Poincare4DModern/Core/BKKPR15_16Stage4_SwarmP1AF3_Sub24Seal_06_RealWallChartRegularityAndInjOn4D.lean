/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_05_RealChartSignedWallFiberIff4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# `Sub24Seal_06`: Full-Box Regularity (`bij_fderiv`), Global `InjOn`, and Embedded Real Corner-Chart Theorem for `SwCaseAAlt_05.swCaseAAltRealWallChart`
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_06_RealWallChartRegularityAndInjOn4D`)

Closes the exact regularity / injectivity gap on `SwCaseAAlt_05.swCaseAAltRealWallModel` and
`SwCaseAAlt_05.swCaseAAltRealWallChart` needed by `SwFPatch_01` (`#277`), `SwBBPush_03` (`#286`),
and `SwCaseAAlt_06` (`#273`) to pull real Stage-4 B-partner finger pushes directly into
`SwCaseAAlt_05` L535 (`hPatch_realChart`) with full `C^∞` immersion regularity and injectivity:

1. **`sub24Seal06WallBox`**:
   Open 4D wall-crossing box `{z : Euc4 | 0 < z 0 ∧ z 0 < 3 / 2 ∧ |z 1| < 2 ∧ |z 2| < 3 / 2 ∧ |z 3| < 3 / 2}`
   containing the entire full-width wall strip `0 < r_u < 3/2`, both exterior flanks `|w| < 2`,
   and the full closed normal disc `ClosedD2` (`|n₀|, |n₁| ≤ 1 < 3/2`).
2. **`sub24Seal06_realWallModel_injOn`**:
   Global injectivity `Set.InjOn (swCaseAAltRealWallModel θ θ₀ e) sub24Seal06WallBox` for ANY
   `|θ| ≤ 3/4`, `e ≠ 0`, `|e| ≤ 1/4`.
3. **`sub24Seal06_realWallModel_bij_fderiv`**:
   Bijective Fréchet derivative `Function.Bijective (fderiv ℝ (swCaseAAltRealWallModel θ θ₀ e) z)`
   at EVERY `z ∈ sub24Seal06WallBox`, proved via an exact lower-triangular polar factorization
   `swCaseAAltRealWallModel = (swarmPolar2D × swarmPolar2D) ∘ sub24Seal06G` (zero 4×4 determinants!).
4. **`sub24Seal06_realWallChart_regular_embedding`** &
   **`sub24Seal06_realWallChart_signedNormal_regular_embedding`**:
   Lifts `ContMDiffOn ∞`, `bij_fderiv`, `InjOn`, AND exact full-width `v6StepDKbB Qv` membership
   (`↔ z 0 = 1 ∧ (z 1) ^ 2 + Real.sin θ ^ 2 ≤ 1`) directly into `(Qv.Q.cornerChart l_y).chart`
   on `sub24Seal06WallBox` (for BOTH normal orientations `sgn_n ∈ {1, -1}`!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private swarmPolar2D contDiff_swarmPolar2D swarmPolar2D_bijective_fderiv swarmDiskAngle from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmShiftedClifford4D

/-- Open 4D box covering `0 < r_u < 3/2`, both exterior flanks `|w| < 2`, and full `ClosedD2`
(`|n₀|, |n₁| ≤ 1 < 3/2`). -/
def sub24Seal06WallBox : Set Euc4 :=
  {z : Euc4 | 0 < z 0 ∧ z 0 < 3 / 2 ∧ |z 1| < 2 ∧ |z 2| < 3 / 2 ∧ |z 3| < 3 / 2}

lemma sub24Seal06WallBox_isOpen : IsOpen sub24Seal06WallBox := by
  have hproj (i : Fin 4) : Continuous (fun z : Euc4 => z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact (isOpen_lt continuous_const (hproj 0)).inter
    ((isOpen_lt (hproj 0) continuous_const).inter
      ((isOpen_lt (hproj 1).abs continuous_const).inter
        ((isOpen_lt (hproj 2).abs continuous_const).inter
          (isOpen_lt (hproj 3).abs continuous_const))))

private lemma sub24Seal06_cos_pos_of_abs_le_three_fourths {θ : ℝ} (hθ : |θ| ≤ 3 / 4) :
    (1 / 2 : ℝ) < Real.cos θ := by
  have hcos := Real.one_sub_sq_div_two_le_cos (x := θ)
  have hsq : θ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [hθ, abs_nonneg θ]
  linarith

private lemma sub24Seal06_angle_lt_pi_div_two {θ e z3 : ℝ}
    (hθ : |θ| ≤ 3 / 4) (he : |e| ≤ 1 / 4) (hz3 : |z3| < 3 / 2) :
    |θ + e * z3| < Real.pi / 2 := by
  have hpi := Real.pi_gt_three
  have hez : |e * z3| < 3 / 8 := by
    rw [abs_mul]; nlinarith [abs_nonneg e, abs_nonneg z3]
  calc |θ + e * z3| ≤ |θ| + |e * z3| := abs_add_le _ _
    _ < 3 / 4 + 3 / 8 := by linarith
    _ < Real.pi / 2 := by linarith

private lemma sub24Seal06_cos_sub_sin_pos {t : ℝ} (ht : |t| ≤ 1 / 8) :
    (1 / 2 : ℝ) < Real.cos t - Real.sin t := by
  have hsin := (abs_le.mp (Real.abs_sin_le_abs.trans ht)).2
  have hcos := Real.one_sub_sq_div_two_le_cos (x := t)
  have ht2 : t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [ht, abs_nonneg t]
  linarith

private lemma sub24Seal06_cos_add_sin_strictMono :
    StrictMonoOn (fun t : ℝ => Real.cos t + Real.sin t) (Set.Icc (-(1 / 8 : ℝ)) (1 / 8)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (Real.continuous_cos.add Real.continuous_sin).continuousOn fun t ht => ?_
  rw [interior_Icc] at ht
  rw [((Real.hasDerivAt_cos t).fun_add (Real.hasDerivAt_sin t)).deriv]
  linarith [sub24Seal06_cos_sub_sin_pos (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)]

private lemma sub24Seal06_rotAngle2D_shift_injOn_half {s t : ℝ} (hs : |s| ≤ 1 / 2) (ht : |t| ≤ 1 / 2)
    (hEq : rotAngle2D (swarmShiftAngle s) torusBaseE0 =
      rotAngle2D (swarmShiftAngle t) torusBaseE0) : s = t := by
  have hsin : Real.sin (swarmShiftAngle s) = Real.sin (swarmShiftAngle t) := by
    simpa [rotAngle2D, torusBaseE0] using congrArg (fun u : Euc 2 => u 1) hEq
  have hpi := Real.pi_gt_three
  have hmem (x : ℝ) (hx : |x| ≤ 1 / 2) :
      swarmShiftAngle x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have hxs : |Real.sin x| ≤ 1 / 2 := Real.abs_sin_le_abs.trans hx
    have hbd : |swarmShiftAngle x| ≤ 1 := by
      unfold swarmShiftAngle
      calc |x + 1 / 16 - 7 / 8 * Real.sin x|
          ≤ |x + 1 / 16| + |7 / 8 * Real.sin x| := abs_sub _ _
        _ ≤ (|x| + |1 / 16|) + (7 / 8) * |Real.sin x| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 8)]
            linarith [abs_add_le x (1 / 16)]
        _ ≤ 1 := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]; linarith
    rcases abs_le.mp hbd with ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith⟩
  exact strictMono_swarmShiftAngle.injective
    (Real.strictMonoOn_sin.injOn (hmem s hs) (hmem t ht) hsin)

private lemma sub24Seal06_norm_rotAngle2D_base (t : ℝ) : ‖rotAngle2D t torusBaseE0‖ = 1 := by
  rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]

/-- Global injectivity of `SwCaseAAlt_05.swCaseAAltRealWallModel θ θ₀ e` on `sub24Seal06WallBox`
for ANY `|θ| ≤ 3/4`, `e ≠ 0`, `|e| ≤ 1/4`. -/
theorem sub24Seal06_realWallModel_injOn {θ θ₀ e : ℝ}
    (hθ : |θ| ≤ 3 / 4) (he0 : e ≠ 0) (he : |e| ≤ 1 / 4) :
    Set.InjOn (swCaseAAltRealWallModel θ θ₀ e) sub24Seal06WallBox := by
  intro x hx y hy hEq
  have hcosθ : (1 / 2 : ℝ) < Real.cos θ := sub24Seal06_cos_pos_of_abs_le_three_fourths hθ
  have hαx : |θ + e * x 3| < Real.pi / 2 := sub24Seal06_angle_lt_pi_div_two hθ he hx.2.2.2.2
  have hαy : |θ + e * y 3| < Real.pi / 2 := sub24Seal06_angle_lt_pi_div_two hθ he hy.2.2.2.2
  have hcos_x : 0 < Real.cos (θ + e * x 3) := Real.cos_pos_of_mem_Ioo (abs_lt.mp hαx)
  let wx1 : ℝ := Real.sin (θ + e * x 3)
  let wy1 : ℝ := Real.sin (θ + e * y 3)
  let wx0 : ℝ := x 1 * (Real.cos (θ + e * x 3) / Real.cos θ)
  let wy0 : ℝ := y 1 * (Real.cos (θ + e * y 3) / Real.cos θ)
  have hwx1 : |wx1 / 8| ≤ 1 / 8 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith [Real.abs_sin_le_one (θ + e * x 3)]
  have hwy1 : |wy1 / 8| ≤ 1 / 8 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith [Real.abs_sin_le_one (θ + e * y 3)]
  have hwx0 : |wx0 / 8| ≤ 1 / 2 := by
    have hcosθ_pos : 0 < Real.cos θ := by linarith
    have hx1 : |x 1| < 2 := hx.2.2.1
    have h1 : |wx0| ≤ 4 := by
      dsimp only [wx0]
      rw [abs_mul, abs_div, abs_of_pos hcos_x, abs_of_pos hcosθ_pos]
      have hdiv : Real.cos (θ + e * x 3) / Real.cos θ ≤ 2 := by
        rw [div_le_iff₀ hcosθ_pos]
        linarith [(abs_le.mp (Real.abs_cos_le_one (θ + e * x 3))).2]
      nlinarith [abs_nonneg (x 1), div_nonneg hcos_x.le hcosθ_pos.le]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hwy0 : |wy0 / 8| ≤ 1 / 2 := by
    have hcosθ_pos : 0 < Real.cos θ := by linarith
    have hy1 : |y 1| < 2 := hy.2.2.1
    have hcos_y : 0 < Real.cos (θ + e * y 3) := Real.cos_pos_of_mem_Ioo (abs_lt.mp hαy)
    have h1 : |wy0| ≤ 4 := by
      dsimp only [wy0]
      rw [abs_mul, abs_div, abs_of_pos hcos_y, abs_of_pos hcosθ_pos]
      have hdiv : Real.cos (θ + e * y 3) / Real.cos θ ≤ 2 := by
        rw [div_le_iff₀ hcosθ_pos]
        linarith [(abs_le.mp (Real.abs_cos_le_one (θ + e * y 3))).2]
      nlinarith [abs_nonneg (y 1), div_nonneg hcos_y.le hcosθ_pos.le]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hr1_pos (t : ℝ) : 0 < 1 - (Real.cos t + Real.sin t) / 64 := by
    linarith [(abs_le.mp (Real.abs_cos_le_one t)).2, (abs_le.mp (Real.abs_sin_le_one t)).2]
  have hr2_pos (t : ℝ) : 0 < 1 - (Real.cos t - Real.sin t) / 64 := by
    linarith [(abs_le.mp (Real.abs_cos_le_one t)).2, (abs_le.mp (Real.abs_sin_le_one t)).1]
  have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hEq
  simp only [swCaseAAltRealWallModel, swarmMeridianBExt, euc4FstCLM, euc4SndCLM,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  have hn1 := congrArg norm h1
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (hr1_pos _).le, Real.norm_of_nonneg (hr1_pos _).le,
    sub24Seal06_norm_rotAngle2D_base, sub24Seal06_norm_rotAngle2D_base, mul_one, mul_one] at hn1
  have hw1_div : wx1 / 8 = wy1 / 8 :=
    sub24Seal06_cos_add_sin_strictMono.injOn (abs_le.mp hwx1) (abs_le.mp hwy1) (by linarith)
  have hw1 : wx1 = wy1 := by linarith
  have harg3 : θ + e * x 3 = θ + e * y 3 :=
    Real.strictMonoOn_sin.injOn ⟨(abs_lt.mp hαx).1.le, (abs_lt.mp hαx).2.le⟩
      ⟨(abs_lt.mp hαy).1.le, (abs_lt.mp hαy).2.le⟩ hw1
  have hz3 : x 3 = y 3 := mul_left_cancel₀ he0 (add_left_cancel harg3)
  have hrot1 : rotAngle2D (swarmShiftAngle (wx0 / 8)) torusBaseE0 =
      rotAngle2D (swarmShiftAngle (wy0 / 8)) torusBaseE0 := by
    apply smul_right_injective Euc2 (hr1_pos (wy1 / 8)).ne'
    simpa [wx1, wy1, wx0, wy0, hw1] using h1
  have hw0_div : wx0 / 8 = wy0 / 8 :=
    sub24Seal06_rotAngle2D_shift_injOn_half hwx0 hwy0 hrot1
  have hw0 : wx0 = wy0 := by linarith
  have hz1 : x 1 = y 1 := by
    dsimp only [wx0, wy0] at hw0
    rw [hz3] at hw0
    have hfac : Real.cos (θ + e * y 3) / Real.cos θ ≠ 0 :=
      (div_pos (Real.cos_pos_of_mem_Ioo (abs_lt.mp hαy)) (by linarith)).ne'
    exact mul_right_cancel₀ hfac hw0
  have h2 := congrArg (fun z => (euc4ToEuc2Prod z).2) hEq
  simp only [swCaseAAltRealWallModel, swarmMeridianBExt, euc4FstCLM, euc4SndCLM,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4, WithLp.ofLp_toLp, Matrix.cons_val_one] at h2
  have hu_eq : x 0 • rotAngle2D (θ₀ + e * x 2) torusBaseE0 =
      y 0 • rotAngle2D (θ₀ + e * y 2) torusBaseE0 := by
    have hsh : swarmDiskShift2D (-(x 0 • rotAngle2D (θ₀ + e * x 2) torusBaseE0)) =
        swarmDiskShift2D (-(y 0 • rotAngle2D (θ₀ + e * y 2) torusBaseE0)) :=
      smul_right_injective Euc2 (hr2_pos (wy1 / 8)).ne' (by simpa [wx1, wy1, hw1] using h2)
    exact neg_inj.mp (swarmDiskShift2D_bijective.1 hsh)
  have hz0 : x 0 = y 0 := by
    have hn := congrArg norm hu_eq
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hx.1.le, Real.norm_of_nonneg hy.1.le,
      sub24Seal06_norm_rotAngle2D_base, sub24Seal06_norm_rotAngle2D_base, mul_one, mul_one] at hn
    exact hn
  have hrot2 : rotAngle2D (θ₀ + e * x 2) torusBaseE0 = rotAngle2D (θ₀ + e * y 2) torusBaseE0 :=
    smul_right_injective Euc2 hy.1.ne' (by rwa [hz0] at hu_eq)
  have hrot_diff : rotAngle2D (e * (x 2 - y 2)) torusBaseE0 = torusBaseE0 := by
    have h := congrArg (rotAngle2D (-(θ₀ + e * y 2))) hrot2
    rw [← rotAngle2D_add, ← rotAngle2D_add,
      show -(θ₀ + e * y 2) + (θ₀ + e * x 2) = e * (x 2 - y 2) by ring,
      show -(θ₀ + e * y 2) + (θ₀ + e * y 2) = 0 by ring] at h
    simpa [rotAngle2D] using h
  have hsin_diff : Real.sin (e * (x 2 - y 2)) = 0 := by
    simpa [rotAngle2D, torusBaseE0] using congrArg (fun u : Euc 2 => u 1) hrot_diff
  have hpi := Real.pi_gt_three
  have hdiff_lt : |e * (x 2 - y 2)| < Real.pi / 2 := by
    have hxy2 : |x 2 - y 2| < 3 := by
      calc |x 2 - y 2| ≤ |x 2| + |y 2| := abs_sub _ _
        _ < 3 / 2 + 3 / 2 := add_lt_add hx.2.2.2.1 hy.2.2.2.1
        _ = 3 := by norm_num
    rw [abs_mul]; nlinarith [abs_nonneg e, abs_nonneg (x 2 - y 2)]
  have harg2 : e * (x 2 - y 2) = 0 :=
    Real.strictMonoOn_sin.injOn ⟨(abs_lt.mp hdiff_lt).1.le, (abs_lt.mp hdiff_lt).2.le⟩
      ⟨by linarith, by linarith⟩ (by simpa using hsin_diff)
  have hz2 : x 2 = y 2 := sub_eq_zero.mp ((mul_eq_zero.mp harg2).resolve_left he0)
  ext i; fin_cases i <;> assumption

private def sub24Seal06P2 (p : Euc4) : Euc4 :=
  euc2ProdToEuc4 (swarmPolar2D (euc4FstCLM p), swarmPolar2D (euc4SndCLM p))

private lemma sub24Seal06P2_contDiff : ContDiff ℝ ∞ sub24Seal06P2 :=
  euc2ProdToEuc4CLM.contDiff.comp
    ((contDiff_swarmPolar2D.comp euc4FstCLM.contDiff).prodMk
      (contDiff_swarmPolar2D.comp euc4SndCLM.contDiff))

private lemma sub24Seal06P2_bij_fderiv {p : Euc4} (hp0 : 0 < p 0) (hp2 : 0 < p 2) :
    Function.Bijective (fderiv ℝ sub24Seal06P2 p) := by
  have h1 : HasFDerivAt (fun x : Euc4 => swarmPolar2D (euc4FstCLM x))
      ((fderiv ℝ swarmPolar2D (euc4FstCLM p)).comp euc4FstCLM) p :=
    (contDiff_swarmPolar2D.differentiable (by simp) _).hasFDerivAt.comp p euc4FstCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun x : Euc4 => swarmPolar2D (euc4SndCLM x))
      ((fderiv ℝ swarmPolar2D (euc4SndCLM p)).comp euc4SndCLM) p :=
    (contDiff_swarmPolar2D.differentiable (by simp) _).hasFDerivAt.comp p euc4SndCLM.hasFDerivAt
  have hP : HasFDerivAt sub24Seal06P2
      (euc2ProdToEuc4CLM.comp (((fderiv ℝ swarmPolar2D (euc4FstCLM p)).comp euc4FstCLM).prod
        ((fderiv ℝ swarmPolar2D (euc4SndCLM p)).comp euc4SndCLM))) p :=
    euc2ProdToEuc4CLM.hasFDerivAt.comp p (h1.prodMk h2)
  rw [hP.fderiv]
  have hinj : Function.Injective (euc2ProdToEuc4CLM.comp
      (((fderiv ℝ swarmPolar2D (euc4FstCLM p)).comp euc4FstCLM).prod
        ((fderiv ℝ swarmPolar2D (euc4SndCLM p)).comp euc4SndCLM))) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv1 : fderiv ℝ swarmPolar2D (euc4FstCLM p) (euc4FstCLM v) = 0 := by
      have h0 := congrArg (fun z => (euc4ToEuc2Prod z).1) hv
      have hzero : (euc4ToEuc2Prod (0 : Euc4)).1 = 0 := by ext i; fin_cases i <;> rfl
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        euc2ProdToEuc4CLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        euc4ToEuc2Prod_euc2ProdToEuc4, hzero] using h0
    have hv2 : fderiv ℝ swarmPolar2D (euc4SndCLM p) (euc4SndCLM v) = 0 := by
      have h0 := congrArg (fun z => (euc4ToEuc2Prod z).2) hv
      have hzero : (euc4ToEuc2Prod (0 : Euc4)).2 = 0 := by ext i; fin_cases i <;> rfl
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        euc2ProdToEuc4CLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        euc4ToEuc2Prod_euc2ProdToEuc4, hzero] using h0
    have hf : euc4FstCLM v = 0 :=
      (swarmPolar2D_bijective_fderiv (show 0 < (euc4FstCLM p) 0 from hp0)).1
        (hv1.trans (map_zero _).symm)
    have hs : euc4SndCLM v = 0 :=
      (swarmPolar2D_bijective_fderiv (show 0 < (euc4SndCLM p) 0 from hp2)).1
        (hv2.trans (map_zero _).symm)
    have hpair : euc4ToEuc2Prod v = (0, 0) := Prod.ext hf hs
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod v, hpair]
    ext i; fin_cases i <;> rfl
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private def sub24Seal06G (θ θ₀ e : ℝ) (z : Euc4) : Euc4 :=
  WithLp.toLp 2
    ![1 - (Real.cos (Real.sin (θ + e * z 3) / 8) + Real.sin (Real.sin (θ + e * z 3) / 8)) / 64,
      swarmShiftAngle (z 1 * (Real.cos (θ + e * z 3) / Real.cos θ) / 8),
      (1 - (Real.cos (Real.sin (θ + e * z 3) / 8) - Real.sin (Real.sin (θ + e * z 3) / 8)) / 64) * z 0,
      swarmDiskAngle (z 0) (θ₀ + Real.pi + e * z 2)]

private lemma sub24Seal06G_contDiff (θ θ₀ e : ℝ) : ContDiff ℝ ∞ (sub24Seal06G θ θ₀ e) := by
  have hc (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hα : ContDiff ℝ ∞ (fun z : Euc4 => θ + e * z 3) := contDiff_const.add (contDiff_const.mul (hc 3))
  have hy : ContDiff ℝ ∞ (fun z : Euc4 => Real.sin (θ + e * z 3) / 8) :=
    (Real.contDiff_sin.comp hα).div_const 8
  have hβ : ContDiff ℝ ∞ (fun z : Euc4 => θ₀ + Real.pi + e * z 2) :=
    contDiff_const.add (contDiff_const.mul (hc 2))
  have hcut : ContDiff ℝ ∞ (fun z : Euc4 => swarmDiskCutoff ((z 0) ^ 2)) :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).comp
      ((hc 0).pow 2)
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact contDiff_const.sub (((Real.contDiff_cos.comp hy).add (Real.contDiff_sin.comp hy)).div_const 64)
  · exact contDiff_swarmShiftAngle.comp (((hc 1).mul ((Real.contDiff_cos.comp hα).div_const _)).div_const 8)
  · exact (contDiff_const.sub (((Real.contDiff_cos.comp hy).sub (Real.contDiff_sin.comp hy)).div_const 64)).mul (hc 0)
  · exact hβ.add (hcut.mul (contDiff_const.sub (contDiff_const.mul (Real.contDiff_sin.comp hβ))))

private lemma sub24Seal06_factor (θ θ₀ e : ℝ) {z : Euc4} (hz0 : 0 < z 0) :
    swCaseAAltRealWallModel θ θ₀ e z = sub24Seal06P2 (sub24Seal06G θ θ₀ e z) := by
  have hneg : -(z 0 • rotAngle2D (θ₀ + e * z 2) torusBaseE0) =
      z 0 • rotAngle2D (θ₀ + Real.pi + e * z 2) torusBaseE0 := by
    have hadd : θ₀ + Real.pi + e * z 2 = (θ₀ + e * z 2) + Real.pi := by ring
    ext i; fin_cases i <;>
      simp [rotAngle2D, torusBaseE0, hadd, Real.cos_add_pi, Real.sin_add_pi]
  unfold swCaseAAltRealWallModel swarmMeridianBExt sub24Seal06P2 sub24Seal06G swarmPolar2D
  apply congrArg euc2ProdToEuc4
  apply Prod.ext
  · simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4]
    rfl
  · simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4]
    change (1 - (Real.cos (Real.sin (θ + e * z 3) / 8) - Real.sin (Real.sin (θ + e * z 3) / 8)) / 64) •
        swarmDiskShift2D (-(z 0 • rotAngle2D (θ₀ + e * z 2) torusBaseE0)) =
      ((1 - (Real.cos (Real.sin (θ + e * z 3) / 8) - Real.sin (Real.sin (θ + e * z 3) / 8)) / 64) * z 0) •
        rotAngle2D (swarmDiskAngle (z 0) (θ₀ + Real.pi + e * z 2)) torusBaseE0
    rw [hneg, swarmDiskShift2D_smul_rotBase hz0 (θ₀ + Real.pi + e * z 2), smul_smul]

private lemma sub24Seal06G_bij_fderiv {θ θ₀ e : ℝ}
    (hθ : |θ| ≤ 3 / 4) (he0 : e ≠ 0) (he : |e| ≤ 1 / 4)
    {z : Euc4} (hz : z ∈ sub24Seal06WallBox) :
    Function.Bijective (fderiv ℝ (sub24Seal06G θ θ₀ e) z) := by
  have hG_diff : DifferentiableAt ℝ (sub24Seal06G θ θ₀ e) z :=
    (sub24Seal06G_contDiff θ θ₀ e).differentiable (by simp) z
  have hcosθ : (1 / 2 : ℝ) < Real.cos θ := sub24Seal06_cos_pos_of_abs_le_three_fourths hθ
  have hα_lt : |θ + e * z 3| < Real.pi / 2 := sub24Seal06_angle_lt_pi_div_two hθ he hz.2.2.2.2
  have hcos_α : 0 < Real.cos (θ + e * z 3) := Real.cos_pos_of_mem_Ioo (abs_lt.mp hα_lt)
  have hy_abs : |Real.sin (θ + e * z 3) / 8| ≤ 1 / 8 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith [Real.abs_sin_le_one (θ + e * z 3)]
  have hinj : Function.Injective (fderiv ℝ (sub24Seal06G θ θ₀ e) z) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hrow (i : Fin 4) :
        fderiv ℝ (fun w : Euc4 => (sub24Seal06G θ θ₀ e w) i) z v = 0 := by
      have hcomp := fderiv_comp z (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt hG_diff
      change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ sub24Seal06G θ θ₀ e) z v = 0
      rw [hcomp, ContinuousLinearMap.comp_apply, hv, map_zero]
    have hproj (k : Fin 4) (u : Euc4) : (EuclideanSpace.proj (𝕜 := ℝ) k : Euc4 →L[ℝ] ℝ) u = u k := rfl
    have hp (i : Fin 4) : HasFDerivAt (fun w : Euc4 => w i) (EuclideanSpace.proj (𝕜 := ℝ) i) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have hdiv_fd : ∀ {f : Euc4 → ℝ} {L : Euc4 →L[ℝ] ℝ} (c : ℝ),
        HasFDerivAt f L z → HasFDerivAt (fun w => f w / c) (c⁻¹ • L) z := by
      intro f L c hf
      simpa only [div_eq_inv_mul] using hf.const_mul c⁻¹
    -- Row 0: determines `v 3 = 0`
    have hα := (hasFDerivAt_const θ z).fun_add ((hp 3).const_mul e)
    have hy := hdiv_fd (8 : ℝ) ((Real.hasDerivAt_sin (θ + e * z 3)).comp_hasFDerivAt z hα)
    have hf0 := (hasFDerivAt_const (1 : ℝ) z).fun_sub
      (hdiv_fd (64 : ℝ) (((Real.hasDerivAt_cos (Real.sin (θ + e * z 3) / 8)).comp_hasFDerivAt z hy).fun_add
        ((Real.hasDerivAt_sin (Real.sin (θ + e * z 3) / 8)).comp_hasFDerivAt z hy)))
    have hv3 : v 3 = 0 := by
      have h0 := hrow 0
      have hfd0 : fderiv ℝ (fun w : Euc4 => (sub24Seal06G θ θ₀ e w) 0) z = _ := hf0.fderiv
      rw [hfd0] at h0
      simp only [sub_apply, smul_apply, add_apply, zero_apply, hproj, smul_eq_mul, zero_add] at h0
      have hcs := sub24Seal06_cos_sub_sin_pos hy_abs
      have hprod : (Real.cos (Real.sin (θ + e * z 3) / 8) - Real.sin (Real.sin (θ + e * z 3) / 8)) *
          (Real.cos (θ + e * z 3) * (e * v 3)) = 0 := by linarith
      have h1 := (mul_eq_zero.mp hprod).resolve_left (by linarith)
      have h2 := (mul_eq_zero.mp h1).resolve_left hcos_α.ne'
      exact (mul_eq_zero.mp h2).resolve_left he0
    -- Row 1: using `v 3 = 0`, determines `v 1 = 0`
    have hc := hdiv_fd (Real.cos θ) ((Real.hasDerivAt_cos (θ + e * z 3)).comp_hasFDerivAt z hα)
    have hg1 := hdiv_fd (8 : ℝ) ((hp 1).fun_mul hc)
    have hf1 := (hasDerivAt_swarmShiftAngle (z 1 * (Real.cos (θ + e * z 3) / Real.cos θ) / 8)).comp_hasFDerivAt z hg1
    have hv1 : v 1 = 0 := by
      have h1 := hrow 1
      have hfd1 : fderiv ℝ (fun w : Euc4 => (sub24Seal06G θ θ₀ e w) 1) z = _ := hf1.fderiv
      rw [hfd1] at h1
      simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, hproj,
        smul_eq_mul, zero_add, hv3, mul_zero, Function.comp_apply] at h1
      have hshift_pos : (0 : ℝ) < 1 - (7 / 8 : ℝ) *
          Real.cos (z 1 * (Real.cos (θ + e * z 3) / Real.cos θ) / 8) := by
        linarith [(abs_le.mp (Real.abs_cos_le_one (z 1 * (Real.cos (θ + e * z 3) / Real.cos θ) / 8))).2]
      have hdiv_pos : 0 < Real.cos (θ + e * z 3) / Real.cos θ := div_pos hcos_α (by linarith)
      have hprod : (1 - (7 / 8 : ℝ) * Real.cos (z 1 * (Real.cos (θ + e * z 3) / Real.cos θ) / 8)) *
          ((Real.cos (θ + e * z 3) / Real.cos θ) * v 1) = 0 := by linarith
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hshift_pos.ne')).resolve_left hdiv_pos.ne'
    -- Row 2: using `v 3 = 0`, determines `v 0 = 0`
    have hr2 := (hasFDerivAt_const (1 : ℝ) z).fun_sub
      (hdiv_fd (64 : ℝ) (((Real.hasDerivAt_cos (Real.sin (θ + e * z 3) / 8)).comp_hasFDerivAt z hy).fun_sub
        ((Real.hasDerivAt_sin (Real.sin (θ + e * z 3) / 8)).comp_hasFDerivAt z hy)))
    have hf2 := hr2.fun_mul (hp 0)
    have hv0 : v 0 = 0 := by
      have h2 := hrow 2
      have hfd2 : fderiv ℝ (fun w : Euc4 => (sub24Seal06G θ θ₀ e w) 2) z = _ := hf2.fderiv
      rw [hfd2] at h2
      simp only [add_apply, sub_apply, smul_apply, zero_apply, hproj, smul_eq_mul,
        zero_add, hv3, mul_zero, sub_self, add_zero, Function.comp_apply] at h2
      have hr2_pos : 0 < 1 - (Real.cos (Real.sin (θ + e * z 3) / 8) -
          Real.sin (Real.sin (θ + e * z 3) / 8)) / 64 := by
        linarith [(abs_le.mp (Real.abs_cos_le_one (Real.sin (θ + e * z 3) / 8))).2,
          (abs_le.mp (Real.abs_sin_le_one (Real.sin (θ + e * z 3) / 8))).1]
      exact (mul_eq_zero.mp h2).resolve_left hr2_pos.ne'
    -- Row 3: using `v 0 = 0`, determines `v 2 = 0`
    have hβ := (hasFDerivAt_const (θ₀ + Real.pi) z).fun_add ((hp 2).const_mul e)
    have hcut_diff : DifferentiableAt ℝ (fun s : ℝ => swarmDiskCutoff (s ^ 2)) (z 0) := by
      change DifferentiableAt ℝ (fun s : ℝ => Real.smoothTransition (4 * (s ^ 2 - 1 / 4))) (z 0)
      have hcd : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition (4 * (s ^ 2 - 1 / 4))) :=
        Real.smoothTransition.contDiff.comp (contDiff_const.mul ((contDiff_id.pow 2).sub contDiff_const))
      exact hcd.differentiable (by simp) (z 0)
    have hcut_fd := hcut_diff.hasDerivAt.comp_hasFDerivAt z (hp 0)
    have hq_fd := (hasFDerivAt_const (1 / 16 : ℝ) z).fun_sub
      (((Real.hasDerivAt_sin (θ₀ + Real.pi + e * z 2)).comp_hasFDerivAt z hβ).const_mul (7 / 8 : ℝ))
    have hf3 := hβ.fun_add (hcut_fd.fun_mul hq_fd)
    have hv2 : v 2 = 0 := by
      have h3 := hrow 3
      have hfd3 : fderiv ℝ (fun w : Euc4 => (sub24Seal06G θ θ₀ e w) 3) z = _ := hf3.fderiv
      rw [hfd3] at h3
      simp only [add_apply, sub_apply, smul_apply, zero_apply, hproj, smul_eq_mul,
        zero_add, hv0, mul_zero, add_zero, Function.comp_apply] at h3
      have hfac : (1 - swarmDiskCutoff ((z 0) ^ 2) * (7 / 8 : ℝ) *
          Real.cos (θ₀ + Real.pi + e * z 2)) * (e * v 2) = 0 := by linarith
      obtain ⟨hc0, hc1⟩ := swarmDiskCutoff_mem_Icc ((z 0) ^ 2)
      have hcos := abs_le.mp (Real.abs_cos_le_one (θ₀ + Real.pi + e * z 2))
      have hpos : 0 < 1 - swarmDiskCutoff ((z 0) ^ 2) * (7 / 8 : ℝ) *
          Real.cos (θ₀ + Real.pi + e * z 2) := by nlinarith
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hpos.ne')).resolve_left he0
    ext i; fin_cases i <;> assumption
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Full-Box Bijective Derivative of `SwCaseAAlt_05.swCaseAAltRealWallModel`**:
For ANY `|θ| ≤ 3/4`, `e ≠ 0`, `|e| ≤ 1/4`, and ANY `z ∈ sub24Seal06WallBox`,
`fderiv ℝ (swCaseAAltRealWallModel θ θ₀ e) z` is bijective! -/
theorem sub24Seal06_realWallModel_bij_fderiv {θ θ₀ e : ℝ}
    (hθ : |θ| ≤ 3 / 4) (he0 : e ≠ 0) (he : |e| ≤ 1 / 4)
    {z : Euc4} (hz : z ∈ sub24Seal06WallBox) :
    Function.Bijective (fderiv ℝ (swCaseAAltRealWallModel θ θ₀ e) z) := by
  have hev : swCaseAAltRealWallModel θ θ₀ e =ᶠ[𝓝 z] (sub24Seal06P2 ∘ sub24Seal06G θ θ₀ e) := by
    filter_upwards [sub24Seal06WallBox_isOpen.mem_nhds hz] with w hw
    exact sub24Seal06_factor θ θ₀ e hw.1
  rw [hev.fderiv_eq, fderiv_comp z (sub24Seal06P2_contDiff.differentiable (by simp) _)
    ((sub24Seal06G_contDiff θ θ₀ e).differentiable (by simp) z)]
  have hp0 : 0 < (sub24Seal06G θ θ₀ e z) 0 := by
    change 0 < 1 - (Real.cos (Real.sin (θ + e * z 3) / 8) + Real.sin (Real.sin (θ + e * z 3) / 8)) / 64
    linarith [(abs_le.mp (Real.abs_cos_le_one (Real.sin (θ + e * z 3) / 8))).2,
      (abs_le.mp (Real.abs_sin_le_one (Real.sin (θ + e * z 3) / 8))).2]
  have hp2 : 0 < (sub24Seal06G θ θ₀ e z) 2 := by
    change 0 < (1 - (Real.cos (Real.sin (θ + e * z 3) / 8) - Real.sin (Real.sin (θ + e * z 3) / 8)) / 64) * z 0
    have hr : 0 < 1 - (Real.cos (Real.sin (θ + e * z 3) / 8) - Real.sin (Real.sin (θ + e * z 3) / 8)) / 64 := by
      linarith [(abs_le.mp (Real.abs_cos_le_one (Real.sin (θ + e * z 3) / 8))).2,
        (abs_le.mp (Real.abs_sin_le_one (Real.sin (θ + e * z 3) / 8))).1]
    exact mul_pos hr hz.1
  exact (sub24Seal06P2_bij_fderiv hp0 hp2).comp (sub24Seal06G_bij_fderiv hθ he0 he hz)

section RealChartEmbedding

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- **Real Corner-Chart Regular Embedding Theorem (`sub24Seal06_realWallChart_regular_embedding`)**:
Lifts `SwCaseAAlt_05.swCaseAAltRealWallChart Qv l_y θ θ₀ e` on the entire open box `sub24Seal06WallBox`
into `(Qv.Q.cornerChart l_y).chart`, proving simultaneously:
1. `ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞` on `sub24Seal06WallBox`,
2. Bijective `fderiv` at EVERY `z ∈ sub24Seal06WallBox`,
3. Global `Set.InjOn` on `sub24Seal06WallBox`,
4. Image strictly inside `(Qv.Q.cornerChart l_y).chart.imgBall`,
5. Exact membership in **literal full-width `v6StepDKbB Qv`**:
   `swCaseAAltRealWallChart Qv l_y θ θ₀ e z ∈ v6StepDKbB Qv ↔ z 0 = 1 ∧ (z 1) ^ 2 + Real.sin θ ^ 2 ≤ 1`
   on every `z = ![r_u, w, n.1 0, n.1 1]` with `n : ClosedD2`! -/
theorem sub24Seal06_realWallChart_regular_embedding
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (l_y : Qv.Q.S.κ) {θ θ₀ e : ℝ}
    (hθ : |θ| ≤ 3 / 4) (he0 : e ≠ 0) (he : |e| ≤ 1 / 4) :
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      (swCaseAAltRealWallChart Qv l_y θ θ₀ e) sub24Seal06WallBox ∧
    (∀ z ∈ sub24Seal06WallBox, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (swCaseAAltRealWallChart Qv l_y θ θ₀ e z) ∘
        swCaseAAltRealWallChart Qv l_y θ θ₀ e) z)) ∧
    Set.InjOn (swCaseAAltRealWallChart Qv l_y θ θ₀ e) sub24Seal06WallBox ∧
    (∀ z ∈ sub24Seal06WallBox,
      swCaseAAltRealWallChart Qv l_y θ θ₀ e z ∈ (Qv.Q.cornerChart l_y).chart.imgBall) ∧
    (∀ (r_u w : ℝ) (n : ClosedD2), 0 < r_u → r_u ≤ 3 / 2 → |w| ≤ 2 →
      (swCaseAAltRealWallChart Qv l_y θ θ₀ e (WithLp.toLp 2 ![r_u, w, n.1 0, n.1 1]) ∈ v6StepDKbB Qv ↔
        r_u = 1 ∧ w ^ 2 + Real.sin θ ^ 2 ≤ 1)) := by
  let C := (Qv.Q.cornerChart l_y).chart
  have hR : 4 * C.scale < C.radius := (Qv.Q.cornerChart l_y).scale_four
  let φ := OpenChart4D_A4.ofSmoothChart4D C hR
  have hBall4 : ∀ z ∈ sub24Seal06WallBox, swCaseAAltRealWallModel θ θ₀ e z ∈ Metric.ball (0 : Euc4) 4 :=
    fun z hz => swCaseAAltRealWallModel_mem_ball4 θ θ₀ e z (by rw [abs_of_pos hz.1]; exact hz.2.1.le)
  have hEq : swCaseAAltRealWallChart Qv l_y θ θ₀ e = φ.map ∘ swCaseAAltRealWallModel θ θ₀ e := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hEq]
    exact φ.smooth_on.comp (swCaseAAltRealWallModel_contDiff θ θ₀ e).contMDiff.contMDiffOn hBall4
  · intro z hz
    rw [hEq]
    exact φ.comp_regular (swCaseAAltRealWallModel_contDiff θ θ₀ e).contDiffAt (hBall4 z hz)
      (sub24Seal06_realWallModel_bij_fderiv hθ he0 he hz)
  · intro x hx y hy hxy
    have hInj4 : Set.InjOn C.scaledEmbed (Metric.closedBall (0 : Euc4) 4) := C.scaledEmbed_injOn hR.le
    exact sub24Seal06_realWallModel_injOn hθ he0 he hx hy
      (hInj4 (Metric.ball_subset_closedBall (hBall4 x hx))
        (Metric.ball_subset_closedBall (hBall4 y hy)) hxy)
  · intro z hz
    exact C.scaledEmbed_subset_imgBall hR.le ⟨_, Metric.ball_subset_closedBall (hBall4 z hz), rfl⟩
  · intro r_u w n hr0 hr32 hw2
    exact swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner_pw l_y hθ he hr0 hr32 hw2 n

/-- **Signed-Normal (`sgn_n ∈ {1, -1}`) Variant Directly Matching `SwBBPush_03`**:
Flipping the first normal coordinate `n₀ ↦ sgn_n * n₀` (`sgn_n = 1` or `-1`) preserves
`ContMDiffOn ∞`, `bij_fderiv`, `InjOn`, `imgBall`, AND full-`ClosedD2` `v6StepDKbB Qv` membership! -/
theorem sub24Seal06_realWallChart_signedNormal_regular_embedding
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (l_y : Qv.Q.S.κ) {θ θ₀ e sgn_n : ℝ}
    (hθ : |θ| ≤ 3 / 4) (he0 : e ≠ 0) (he : |e| ≤ 1 / 4)
    (hsgn : sgn_n = 1 ∨ sgn_n = -1) :
    let F : Euc4 → M := fun z =>
      swCaseAAltRealWallChart Qv l_y θ θ₀ e (WithLp.toLp 2 ![z 0, z 1, sgn_n * z 2, z 3])
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F sub24Seal06WallBox ∧
    (∀ z ∈ sub24Seal06WallBox, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) ∧
    Set.InjOn F sub24Seal06WallBox ∧
    (∀ z ∈ sub24Seal06WallBox, F z ∈ (Qv.Q.cornerChart l_y).chart.imgBall) ∧
    (∀ (r_u w : ℝ) (n : ClosedD2), 0 < r_u → r_u ≤ 3 / 2 → |w| ≤ 2 →
      (F (WithLp.toLp 2 ![r_u, w, n.1 0, n.1 1]) ∈ v6StepDKbB Qv ↔
        r_u = 1 ∧ w ^ 2 + Real.sin θ ^ 2 ≤ 1)) := by
  intro F
  have hsgn_abs : |sgn_n| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_sq : sgn_n * sgn_n = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  let J : Euc4 →L[ℝ] Euc4 :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 4 =>
        match i with
        | 0 => EuclideanSpace.proj (𝕜 := ℝ) 0
        | 1 => EuclideanSpace.proj (𝕜 := ℝ) 1
        | 2 => sgn_n • EuclideanSpace.proj (𝕜 := ℝ) 2
        | 3 => EuclideanSpace.proj (𝕜 := ℝ) 3)
  have hJ_app : ∀ z : Euc4, J z = WithLp.toLp 2 ![z 0, z 1, sgn_n * z 2, z 3] := fun z => by
    ext i; fin_cases i <;> rfl
  have hJ_inv : ∀ z : Euc4, J (J z) = z := fun z => by
    ext i; fin_cases i
    · rfl
    · rfl
    · change sgn_n * (sgn_n * z 2) = z 2; rw [← mul_assoc, hsgn_sq, one_mul]
    · rfl
  have hJ_bij : Function.Bijective J :=
    ⟨fun x y h => by have := congrArg J h; rwa [hJ_inv, hJ_inv] at this,
     fun y => ⟨J y, hJ_inv y⟩⟩
  have hJ_box : ∀ z ∈ sub24Seal06WallBox, J z ∈ sub24Seal06WallBox := fun z hz => by
    rw [hJ_app]
    refine ⟨hz.1, hz.2.1, hz.2.2.1, ?_, hz.2.2.2.2⟩
    change |sgn_n * z 2| < 3 / 2
    rw [abs_mul, hsgn_abs, one_mul]; exact hz.2.2.2.1
  have hF_eq : F = swCaseAAltRealWallChart Qv l_y θ θ₀ e ∘ J := funext fun z => by
    simp only [F, Function.comp_apply, hJ_app]
  obtain ⟨hCD, _, hInj, hImg, hMem⟩ :=
    sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner_pw l_y hθ he0 he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hF_eq]; exact hCD.comp J.contDiff.contMDiff.contMDiffOn hJ_box
  · intro z hz
    let C := (Qv.Q.cornerChart l_y).chart
    have hR : 4 * C.scale < C.radius := (Qv.Q.cornerChart l_y).scale_four
    let φ := OpenChart4D_A4.ofSmoothChart4D C hR
    have hBall4 : swCaseAAltRealWallModel θ θ₀ e (J z) ∈ Metric.ball (0 : Euc4) 4 :=
      swCaseAAltRealWallModel_mem_ball4 θ θ₀ e (J z)
        (by rw [abs_of_pos (hJ_box z hz).1]; exact (hJ_box z hz).2.1.le)
    have hF_phi : F = φ.map ∘ (swCaseAAltRealWallModel θ θ₀ e ∘ J) := hF_eq
    rw [hF_phi]
    refine φ.comp_regular
      ((swCaseAAltRealWallModel_contDiff θ θ₀ e).comp J.contDiff).contDiffAt hBall4 ?_
    rw [fderiv_comp z ((swCaseAAltRealWallModel_contDiff θ θ₀ e).differentiable (by simp) (J z))
      J.differentiableAt, J.fderiv]
    exact (sub24Seal06_realWallModel_bij_fderiv hθ he0 he (hJ_box z hz)).comp hJ_bij
  · intro x hx y hy hxy
    rw [hF_eq] at hxy
    exact hJ_bij.1 (hInj (hJ_box x hx) (hJ_box y hy) hxy)
  · intro z hz
    rw [hF_eq]; exact hImg (J z) (hJ_box z hz)
  · intro r_u w n hr0 hr32 hw2
    let n' : ClosedD2 := ⟨WithLp.toLp 2 ![sgn_n * n.1 0, n.1 1], by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖(WithLp.toLp 2 ![sgn_n * n.1 0, n.1 1] : Euc 2)‖ ^ 2 = ‖n.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
        have : (sgn_n * n.1 0) ^ 2 = (n.1 0) ^ 2 := by nlinarith [hsgn_sq]
        linarith
      have hle : ‖n.1‖ ≤ 1 := mem_closedBall_zero_iff.mp n.2
      nlinarith [norm_nonneg (WithLp.toLp 2 ![sgn_n * n.1 0, n.1 1] : Euc 2), norm_nonneg n.1]⟩
    simpa [F, n'] using hMem r_u w n' hr0 hr32 hw2

end RealChartEmbedding

#print axioms sub24Seal06_realWallModel_injOn
#print axioms sub24Seal06_realWallModel_bij_fderiv
#print axioms sub24Seal06_realWallChart_regular_embedding
#print axioms sub24Seal06_realWallChart_signedNormal_regular_embedding

end Poincare4DModern.Core
