/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02D_SafeSplitRampAndPoleToDonor4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# `SwFinal_InstC_01D1`: Graph-Straightening `Φ_str` & Clifford Neck Patch (`α = 0`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_01D1_CliffordNeckFlat04D`)

Slice 4A (`≤ 30 KB`) of `SwFinal_InstC_01`:
1. `swFinalInstC01_Φ_str`: global normal-preserving graph-straightening diffeo `(u', v) ↦ (u' + (a_k v - x₀.1), v)`.
2. `swFinalInstC01_fmod0_mem_v0ModelExactNeck`: `α = 0` donor core near `0` lies in `v0ModelExactNeck`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

open private swP1MidJ_02D2_fst_mk swP1MidJ_02D2_snd_mk from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02D2_ParamEucUpperSplice4D
open private swP1MidJ_02D_Fmod swP1MidJ_02D_modelParTorus_joint from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02D_SafeSplitRampAndPoleToDonor4D

section SwFinalInstC01D1

/-- Global normal-preserving graph-straightening diffeomorphism `Φ_str (u', v) = (u' + (a_k v - x₀.1), v)`. -/
def swFinalInstC01_Φ_str (x₀ : ClosedD2) (a_k : Euc 2 → Euc 2) (hak_cd : ContDiff ℝ ∞ a_k) :
    SmoothEucDiffeo 4 where
  toEquiv := {
    toFun := fun z => euc2ProdToEuc4 (euc4FstCLM z + (a_k (euc4SndCLM z) - x₀.1), euc4SndCLM z)
    invFun := fun z => euc2ProdToEuc4 (euc4FstCLM z - (a_k (euc4SndCLM z) - x₀.1), euc4SndCLM z)
    left_inv := fun z => by
      dsimp only; rw [swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, add_sub_cancel_right]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z
    right_inv := fun z => by
      dsimp only; rw [swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, sub_add_cancel]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z }
  contDiff_toFun := euc2ProdToEuc4CLM.contDiff.comp
    ((euc4FstCLM.contDiff.add ((hak_cd.comp euc4SndCLM.contDiff).sub contDiff_const)).prodMk euc4SndCLM.contDiff)
  contDiff_invFun := euc2ProdToEuc4CLM.contDiff.comp
    ((euc4FstCLM.contDiff.sub ((hak_cd.comp euc4SndCLM.contDiff).sub contDiff_const)).prodMk euc4SndCLM.contDiff)

/-- Near `q = 0`, the `α = 0` model parallel-torus core `swP1MidJ_02D_Fmod 0 (q, 0)` lies in `v0ModelExactNeck`. -/
theorem swFinalInstC01_fmod0_mem_v0ModelExactNeck :
    ∃ r_neck : ℝ, 0 < r_neck ∧ r_neck ≤ 1 / 8 ∧
      ∀ q : Euc 2, ‖q‖ < r_neck → swP1MidJ_02D_Fmod 0 (euc2ProdToEuc4 (q, 0)) ∈ v0ModelExactNeck := by
  let ψ₁ : ℝ → ℝ := fun s => swarmShiftAngle (swarmThetaPreLong s)
  have hψ1_cd : ContDiff ℝ ∞ ψ₁ := contDiff_swarmShiftAngle.comp contDiff_swarmThetaPreLong
  have hψ1_0 : ψ₁ 0 = 0 := by dsimp only [ψ₁]; rw [swarmThetaPreLong_zero, swarmShiftAngle_swarmZeroAngle]
  have hψ1_anti : StrictAntiOn ψ₁ (Icc (-(1 / 10 : ℝ)) (1 / 10)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hψ1_cd.continuous.continuousOn fun s hs => ?_
    rw [interior_Icc] at hs
    have h1 : HasDerivAt ψ₁ (deriv swarmShiftAngle (swarmThetaPreLong s) * deriv swarmThetaPreLong s) s :=
      ((contDiff_swarmShiftAngle.differentiable (by simp) _).hasDerivAt).comp s
        ((contDiff_swarmThetaPreLong.differentiable (by simp) _).hasDerivAt)
    rw [h1.deriv]
    exact mul_neg_of_pos_of_neg (by linarith [deriv_swarmShiftAngle_ge (swarmThetaPreLong s)])
      (deriv_swarmThetaPreLong_neg (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]))
  have hlo : ψ₁ (1 / 10) < 0 := hψ1_0 ▸ hψ1_anti ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hhi : 0 < ψ₁ (-(1 / 10)) := hψ1_0 ▸ hψ1_anti ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  let η : ℝ := min (-ψ₁ (1 / 10)) (ψ₁ (-(1 / 10)))
  have hη0 : 0 < η := lt_min (by linarith) hhi
  obtain ⟨_, _, _, hF00, hdF0, _, hF0_norm⟩ := swP1MidJ_02D_modelParTorus_joint
  let g0 : Euc 2 → Euc 2 := fun q => euc4FstCLM (swP1MidJ_02D_Fmod 0 (euc2ProdToEuc4 (q, 0)))
  have h04 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  have hg0_cont : ContinuousAt g0 0 :=
    (euc4FstCLM.continuous.continuousAt.comp (h04 ▸ hdF0.continuousAt)).comp
      (euc2ProdToEuc4CLM.continuous.continuousAt.comp (continuousAt_id.prodMk continuousAt_const))
  have hg0_0 : g0 0 = torusBaseE0 := by
    change euc4FstCLM (swP1MidJ_02D_Fmod 0 (euc2ProdToEuc4 (0, 0))) = _
    rw [h04, hF00]; ext i; fin_cases i <;> simp [euc4FstCLM, euc4ToEuc2Prod, DiffTop.cliffordParam, torusBaseE0]
  obtain ⟨r₀, hr0, hr0_bd⟩ := continuousAt_iff.mp hg0_cont (min (1 / 2) (η / 2)) (lt_min (by norm_num) (half_pos hη0))
  refine ⟨min r₀ (1 / 8), lt_min hr0 (by norm_num), min_le_right _ _, fun q hq => ?_⟩
  obtain ⟨hn1_sq, hn2_sq⟩ := hF0_norm q (hq.trans_le (min_le_right _ _))
  set w := swP1MidJ_02D_Fmod 0 (euc2ProdToEuc4 (q, 0))
  have hb_norm : ‖euc4SndCLM w‖ = 1 := by nlinarith [hn2_sq, norm_nonneg (euc4SndCLM w)]
  have hdist : ‖euc4FstCLM w - torusBaseE0‖ < min (1 / 2) (η / 2) := by
    have h1 := hr0_bd (by rw [dist_zero_right]; exact hq.trans_le (min_le_left _ _))
    rwa [dist_eq_norm, hg0_0] at h1
  have ha0_gt : (1 / 2 : ℝ) < (euc4FstCLM w) 0 := by
    have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4FstCLM w - torusBaseE0) (0 : Fin 2)).trans_lt (hdist.trans_le (min_le_left _ _))
    have hsub : (euc4FstCLM w - torusBaseE0) 0 = (euc4FstCLM w) 0 - 1 := by simp [torusBaseE0]
    rw [hsub, abs_lt] at h1; linarith
  have ha1_lt : |(euc4FstCLM w) 1| < min (1 / 2) (η / 2) := by
    have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4FstCLM w - torusBaseE0) (1 : Fin 2)).trans_lt hdist
    have hsub : (euc4FstCLM w - torusBaseE0) 1 = (euc4FstCLM w) 1 := by simp [torusBaseE0]
    rwa [hsub] at h1
  have ha1_half : |(euc4FstCLM w) 1| < 1 / 2 := ha1_lt.trans_le (min_le_left _ _)
  let θ₁ : ℝ := Real.arcsin ((euc4FstCLM w) 1)
  have ha_eq : euc4FstCLM w = rotAngle2D θ₁ torusBaseE0 := by
    have hsq : (euc4FstCLM w) 0 ^ 2 + (euc4FstCLM w) 1 ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn1_sq; simpa [Real.norm_eq_abs, sq_abs] using hn1_sq
    rw [rotAngle2D_torusBaseE0]; ext i; fin_cases i
    · change (euc4FstCLM w) 0 = Real.cos (Real.arcsin ((euc4FstCLM w) 1))
      rw [Real.cos_arcsin, show 1 - (euc4FstCLM w) 1 ^ 2 = (euc4FstCLM w) 0 ^ 2 by linarith, Real.sqrt_sq (by linarith)]
    · change (euc4FstCLM w) 1 = Real.sin (Real.arcsin ((euc4FstCLM w) 1))
      exact (Real.sin_arcsin (by linarith [(abs_lt.mp ha1_half).1]) (by linarith [(abs_lt.mp ha1_half).2])).symm
  have hθ1_le : |θ₁| ≤ η := by
    have h1 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → Real.arcsin y ≤ 2 * y := fun y hy0 hy2 => by
      have hsin : Real.sin (Real.arcsin y) ≤ Real.sin (2 * y) := by
        rw [Real.sin_arcsin (by linarith) (by linarith)]
        rcases eq_or_lt_of_le hy0 with rfl | hpos
        · simp
        · have hsc := Real.sin_gt_sub_cube (show 0 < 2 * y by linarith)
          have hsq : y ^ 2 ≤ 1 / 4 := by nlinarith only [hy0, hy2]
          have hcub : (2 * y) ^ 3 / 6 ≤ y := by
            have h3 : y * y ^ 2 ≤ y * (1 / 4) := mul_le_mul_of_nonneg_left hsq hy0
            nlinarith only [h3, hy0]
          linarith
      by_contra hgt; push Not at hgt
      linarith [Real.strictMonoOn_sin ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
        ⟨Real.neg_pi_div_two_le_arcsin y, Real.arcsin_le_pi_div_two y⟩ hgt]
    have ha1_le : |(euc4FstCLM w) 1| ≤ 1 / 2 := ha1_half.le
    have habs : |θ₁| ≤ 2 * |(euc4FstCLM w) 1| := by
      rcases le_total 0 ((euc4FstCLM w) 1) with h0 | h0
      · rw [abs_of_nonneg (Real.arcsin_nonneg.mpr h0), abs_of_nonneg h0]; exact h1 _ h0 (by rwa [abs_of_nonneg h0] at ha1_le)
      · rw [abs_of_nonpos (Real.arcsin_nonpos.mpr h0), abs_of_nonpos h0, ← Real.arcsin_neg]
        exact h1 _ (by linarith) (by rwa [abs_of_nonpos h0] at ha1_le)
    have h2 : |(euc4FstCLM w) 1| < η / 2 := ha1_lt.trans_le (min_le_right _ _)
    linarith
  have hθ1_mem : θ₁ ∈ Icc (ψ₁ (1 / 10)) (ψ₁ (-(1 / 10))) :=
    ⟨by linarith [(abs_le.mp hθ1_le).1, min_le_left (-ψ₁ (1 / 10)) (ψ₁ (-(1 / 10)))],
     by linarith [(abs_le.mp hθ1_le).2, min_le_right (-ψ₁ (1 / 10)) (ψ₁ (-(1 / 10)))]⟩
  obtain ⟨s, hs_Icc, hs_eq⟩ := intermediate_value_Icc' (show (-(1 / 10 : ℝ)) ≤ 1 / 10 by norm_num)
    hψ1_cd.continuous.continuousOn hθ1_mem
  let z2 : ℂ := ⟨(euc4SndCLM w) 0, (euc4SndCLM w) 1⟩
  have hz2_norm : ‖z2‖ = 1 := by
    have hsq : (euc4SndCLM w) 0 ^ 2 + (euc4SndCLM w) 1 ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn2_sq; simpa [Real.norm_eq_abs, sq_abs] using hn2_sq
    rw [Complex.norm_def, Complex.normSq_apply]; dsimp only [z2]
    rw [show (euc4SndCLM w) 0 * (euc4SndCLM w) 0 + (euc4SndCLM w) 1 * (euc4SndCLM w) 1 = 1 by nlinarith only [hsq], Real.sqrt_one]
  let θ₂ : ℝ := Complex.arg z2
  have hθ2_eq : euc4SndCLM w = rotAngle2D θ₂ torusBaseE0 := by
    have hz2_ne : z2 ≠ 0 := norm_ne_zero_iff.mp (by rw [hz2_norm]; norm_num)
    rw [rotAngle2D_torusBaseE0]; ext i; fin_cases i
    · change (euc4SndCLM w) 0 = Real.cos (Complex.arg z2)
      rw [Complex.cos_arg hz2_ne, hz2_norm, div_one]
    · change (euc4SndCLM w) 1 = Real.sin (Complex.arg z2)
      rw [Complex.sin_arg, hz2_norm, div_one]
  obtain ⟨φ₂, hφ2_eq⟩ := swarmShiftAngle_surjective θ₂
  have hs_sq : s ^ 2 ≤ 1 / 100 := by nlinarith [hs_Icc.1, hs_Icc.2]
  have hrt_pos : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr (by linarith)
  let u_vec : Euc 3 := !₂[Real.sqrt (1 - s ^ 2) * Real.cos φ₂, Real.sqrt (1 - s ^ 2) * Real.sin φ₂, s]
  have hu_norm : ‖u_vec‖ = 1 := by
    have hsq : ‖u_vec‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [u_vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 - s ^ 2 by linarith), Real.cos_sq_add_sin_sq φ₂]
    nlinarith [hsq, norm_nonneg u_vec]
  let u : SphereS2 := ⟨u_vec, mem_sphere_zero_iff_norm.mpr hu_norm⟩
  have hu_neck : u ∈ swarmContractionNeck := by change |s| ≤ 1 / 2; rw [abs_le]; constructor <;> linarith [hs_Icc.1, hs_Icc.2]
  refine ⟨u, hu_neck, ?_⟩
  have hxy_eq : swarmXY u.1 = Real.sqrt (1 - s ^ 2) • rotAngle2D φ₂ torusBaseE0 := by
    rw [rotAngle2D_torusBaseE0]; ext i; fin_cases i <;> simp [swarmXY, u, u_vec]
  have hxy_ge : 3 / 4 ≤ ‖swarmXY u.1‖ := by
    rw [hxy_eq, norm_smul, Real.norm_of_nonneg hrt_pos.le, norm_rotAngle2D, norm_torusBaseE0, mul_one,
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hpsi : swarmBlendNeckShifted (1 / 16) (u.1, 0) = swarmPsiShift (swarmBlendNeckRaw (1 / 16) (u.1, 0)) := by
    refine swarmBlendNeckShifted_eq_psi_raw (1 / 16) (u.1, 0) hxy_ge ?_ ?_
    · rw [swarmClamp2D_eq_self (by simp), show u.1 2 = s from rfl, swarmR1_eq_one (by linarith)]; simp
    · rw [swarmClamp2D_eq_self (by simp), show u.1 2 = s from rfl, swarmBeta_eq_zero (by linarith)]; simp; norm_num
  have hraw := swarmBlendNeckRaw_on_sphere_neck (η := 1 / 16) u ⟨0, mem_closedBall_self zero_le_one⟩
    (by change |s| ≤ 5 / 8; rw [abs_le]; constructor <;> linarith [hs_Icc.1, hs_Icc.2])
  change swarmBlendNeckShifted (1 / 16) (u.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1) = w
  rw [show swarmBlendNeckShifted (1 / 16) (u.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1) =
    swarmPsiShift (swarmBlendNeckRaw (1 / 16) (u.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1)) from hpsi, hraw]
  dsimp only
  rw [show u.1 2 = s from rfl, swarmR1_eq_one (by linarith), swarmR2_eq_one (by linarith), hxy_eq]
  simp only [PiLp.zero_apply, mul_zero, zero_div, add_zero, sub_zero, Real.cos_zero, Real.sin_zero,
    sub_self, show ((1 - (1 : ℝ) / 64) / (63 / 64)) = 1 by norm_num, mul_one, one_smul,
    smul_smul, one_div_mul_cancel hrt_pos.ne']
  unfold swarmPsiShift
  simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4, swarmAngleShift2D_rotBase]
  rw [hφ2_eq, show swarmShiftAngle (swarmThetaPreLong s) = θ₁ from hs_eq, ← ha_eq, ← hθ2_eq]
  exact euc2ProdToEuc4_euc4ToEuc2Prod w

end SwFinalInstC01D1

#print axioms swFinalInstC01_Φ_str
#print axioms swFinalInstC01_fmod0_mem_v0ModelExactNeck

end Poincare4DModern.Core
