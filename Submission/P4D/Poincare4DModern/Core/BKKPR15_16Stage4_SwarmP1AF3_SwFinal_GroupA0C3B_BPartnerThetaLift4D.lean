/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B3_FourRegionParBDocks4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Group A0C3B: Global `C^∞` Strictly Monotone B-Partner Angle Lifts (`SwFinal_GroupA0C3B`)
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section BPartnerThetaLift

/-- Global `C^∞` strictly increasing angle lift of `swarmPuncDiskDiffeo2D` on `S¹`. -/
def swFinalA0C3PuncAng (t : ℝ) : ℝ :=
  (swarmStepAngleC 1)^[swarmStepCount] (circlePinchAngle (1 / 64) t)

/-- Global `C^∞` strictly increasing `torusAntiE0`-centered angle lift for `swV3BGlue06ThetaAng`. -/
def swFinalA0C3ThetaLift (w₁ : ℝ) : ℝ :=
  swFinalA0C3PuncAng (Real.pi + swV3BGlue06ThetaAng w₁) - Real.pi

/-- Global `C^∞` strictly increasing pinched wall angle `s_wall(w₁)` for Stage-1 `.parallelTorus`. -/
def swFinalA0C3SWall (ρ w₁ : ℝ) : ℝ :=
  swarmNarrowPinchAngle ρ (swFinalA0C3ThetaLift w₁)

private lemma swFinalA0C3_stepIter_props :
    ∀ k : ℕ, ContDiff ℝ ∞ ((swarmStepAngleC 1)^[k]) ∧
      (∀ θ : ℝ, ((1 / 2 : ℝ) ^ k) ≤ deriv ((swarmStepAngleC 1)^[k]) θ) ∧
      (∀ θ : ℝ, θ ≤ (swarmStepAngleC 1)^[k] θ) ∧
      (∀ θ : ℝ, (swarmStepAngleC 1)^[k] θ ≤ θ + (k : ℝ) * swarmStepT) := by
  intro k; induction k with
  | zero => refine ⟨contDiff_id, fun _ => by simp, fun _ => le_rfl, fun _ => by simp⟩
  | succ k ih =>
    rcases ih with ⟨hcd, hder, hge, hle⟩
    have hEq : (swarmStepAngleC 1)^[k + 1] = swarmStepAngleC 1 ∘ (swarmStepAngleC 1)^[k] :=
      funext fun θ => Function.iterate_succ_apply' _ k θ
    rw [hEq]
    refine ⟨(contDiff_swarmStepAngleC 1).comp hcd, fun θ => ?_, fun θ => ?_, fun θ => ?_⟩
    · have hd1 := ((contDiff_swarmStepAngleC 1).differentiable (by simp) (((swarmStepAngleC 1)^[k]) θ)).hasDerivAt
      have hd2 := (hcd.differentiable (by simp) θ).hasDerivAt
      rw [(hd1.comp θ hd2).deriv, pow_succ']
      have hd_ge : (1 / 2 : ℝ) ≤ deriv (swarmStepAngleC 1) (((swarmStepAngleC 1)^[k]) θ) :=
        deriv_swarmStepAngleC_ge (by norm_num) le_rfl (((swarmStepAngleC 1)^[k]) θ)
      exact mul_le_mul hd_ge (hder θ) (by positivity) (by linarith)
    · have h1 : ((swarmStepAngleC 1)^[k]) θ ≤ swarmStepAngleC 1 (((swarmStepAngleC 1)^[k]) θ) := by
        set x := ((swarmStepAngleC 1)^[k]) θ; unfold swarmStepAngleC
        nlinarith [(swarmStepBump_bounds (Real.cos x)).1, swarmStepT_pos]
      exact (hge θ).trans h1
    · have h1 : swarmStepAngleC 1 (((swarmStepAngleC 1)^[k]) θ) ≤ ((swarmStepAngleC 1)^[k]) θ + swarmStepT := by
        set x := ((swarmStepAngleC 1)^[k]) θ; unfold swarmStepAngleC
        nlinarith [(swarmStepBump_bounds (Real.cos x)).2, swarmStepT_pos]
      have h2 := hle θ; change swarmStepAngleC 1 (((swarmStepAngleC 1)^[k]) θ) ≤ _; push_cast; linarith

lemma swFinalA0C3PuncAng_contDiff : ContDiff ℝ ∞ swFinalA0C3PuncAng :=
  (swFinalA0C3_stepIter_props swarmStepCount).1.comp
    (contDiff_circlePinchAngle.comp (contDiff_const.prodMk contDiff_id))

lemma swFinalA0C3PuncAng_deriv_pos (t : ℝ) : 0 < deriv swFinalA0C3PuncAng t := by
  have hd1 := ((swFinalA0C3_stepIter_props swarmStepCount).1.differentiable (by simp) (circlePinchAngle (1 / 64) t)).hasDerivAt
  have hd2 := hasDerivAt_circlePinchAngle (1 / 64) t
  change 0 < deriv (((swarmStepAngleC 1)^[swarmStepCount]) ∘ circlePinchAngle (1 / 64)) t
  rw [(hd1.comp t hd2).deriv]
  have h1 : 0 < deriv ((swarmStepAngleC 1)^[swarmStepCount]) (circlePinchAngle (1 / 64) t) :=
    lt_of_lt_of_le (by positivity) ((swFinalA0C3_stepIter_props swarmStepCount).2.1 _)
  have h2 : (1 / 64 : ℝ) ≤ 1 + (1 - 1 / 64) * circlePinchDeltaDeriv t := circlePinchAngle_deriv_ge (by norm_num) t
  nlinarith

lemma swFinalA0C3ThetaLift_contDiff : ContDiff ℝ ∞ swFinalA0C3ThetaLift := by
  unfold swFinalA0C3ThetaLift swV3BGlue06ThetaAng
  exact (swFinalA0C3PuncAng_contDiff.comp (contDiff_const.add (contDiff_const.add (contDiff_const.mul contDiff_id)))).sub
    contDiff_const

lemma swFinalA0C3ThetaLift_deriv_pos (w₁ : ℝ) : 0 < deriv swFinalA0C3ThetaLift w₁ := by
  have h1 : HasDerivAt (fun x : ℝ => Real.pi + swV3BGlue06ThetaAng x) (25 / 6 : ℝ) w₁ := by
    unfold swV3BGlue06ThetaAng
    simpa using (((hasDerivAt_id w₁).const_mul (25 / 6 : ℝ)).const_add (-(19 / 16 : ℝ))).const_add Real.pi
  have hd := ((swFinalA0C3PuncAng_contDiff.differentiable (by simp) (Real.pi + swV3BGlue06ThetaAng w₁)).hasDerivAt.comp w₁ h1).sub_const Real.pi
  change 0 < deriv (fun x => (swFinalA0C3PuncAng ∘ fun x => Real.pi + swV3BGlue06ThetaAng x) x - Real.pi) w₁
  rw [hd.deriv]; exact mul_pos (swFinalA0C3PuncAng_deriv_pos _) (by norm_num)

lemma swFinalA0C3ThetaLift_strictMono : StrictMono swFinalA0C3ThetaLift :=
  strictMono_of_deriv_pos swFinalA0C3ThetaLift_deriv_pos

lemma swFinalA0C3SWall_contDiff (ρ : ℝ) : ContDiff ℝ ∞ (swFinalA0C3SWall ρ) :=
  (contDiff_swarmNarrowPinchAngle.comp (contDiff_const.prodMk contDiff_id)).comp swFinalA0C3ThetaLift_contDiff

lemma swFinalA0C3SWall_deriv_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (w₁ : ℝ) :
    0 < deriv (swFinalA0C3SWall ρ) w₁ := by
  have h1 := (hasDerivAt_swarmNarrowPinchAngle ρ (swFinalA0C3ThetaLift w₁)).comp w₁
    (swFinalA0C3ThetaLift_contDiff.differentiable (by simp) w₁).hasDerivAt
  change 0 < deriv (swarmNarrowPinchAngle ρ ∘ swFinalA0C3ThetaLift) w₁
  rw [h1.deriv]
  exact mul_pos (lt_of_lt_of_le hρ0 (swarmNarrowPinchAngle_deriv_ge hρ1 _)) (swFinalA0C3ThetaLift_deriv_pos w₁)

lemma swFinalA0C3SWall_strictMono {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    StrictMono (swFinalA0C3SWall ρ) :=
  strictMono_of_deriv_pos (swFinalA0C3SWall_deriv_pos hρ0 hρ1)

lemma swFinalA0C3_puncDisk_eq_rotBase {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi + 3 / 8) :
    swarmPuncDiskDiffeo2D.toEquiv (rotAngle2D t torusBaseE0) =
      rotAngle2D (swFinalA0C3PuncAng t) torusBaseE0 := by
  have hpi := Real.pi_gt_three
  have hpinch : swarmPinchAtE0Disk2D (rotAngle2D t torusBaseE0) =
      rotAngle2D (circlePinchAngle (1 / 64) t) torusBaseE0 := by
    by_cases h34 : t ≤ 3 / 4
    · have h := swarmPinchAtE0Disk2D_polar zero_lt_one t
      dsimp only at h
      rw [one_smul, one_smul, one_pow, swarmRadRamp_one_of_ge (by norm_num)] at h
      rw [h, show (1 : ℝ) - 63 / 64 * 1 = 1 / 64 by norm_num]
      have hcos_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hsin_lt : |Real.sin t| < 7 / 8 := Real.abs_sin_le_abs.trans_lt (by rw [abs_of_nonneg ht0]; linarith)
      have hcond : (rotAngle2D t torusAntiE0) 0 < 0 ∧
          |(rotAngle2D t torusAntiE0) 1| < 7 / 8 * ‖rotAngle2D t torusAntiE0‖ := by
        rw [norm_rotAngle2D, norm_torusAntiE0, mul_one, rotAngle2D_torusAntiE0]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg]; exact ⟨by linarith, hsin_lt⟩
      have hcp : circlePinchMap (1 / 64) (rotAngle2D t torusAntiE0) =
          rotAngle2D (circlePinchAngle (1 / 64) t) torusAntiE0 := by
        unfold circlePinchMap; rw [ite_eq_left hcond]; dsimp only
        rw [norm_rotAngle2D, norm_torusAntiE0, one_smul, div_one, rotAngle2D_torusAntiE0]
        have h1 : (WithLp.toLp 2 ![-Real.cos t, -Real.sin t] : Euc 2) 1 = -Real.sin t := by simp
        rw [h1, neg_neg, Real.arcsin_sin (by linarith) (by linarith), rotAngle2D_torusAntiE0]
      rw [hcp]; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0]
    · push Not at h34
      rw [circlePinchAngle_eq_self (by rw [abs_of_nonneg ht0]; exact h34.le)]
      by_cases hcos : Real.cos t ≤ 0
      · exact swarmPinchAtE0Disk2D_eq_id_of_nonpos (by rw [rotAngle2D_torusBaseE0]; simpa using hcos)
      · push Not at hcos
        have ht_lt : t < Real.pi / 2 := by
          by_contra hge; push Not at hge
          have hle : Real.cos t ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith)
          linarith
        have h := swarmPinchAtE0Disk2D_polar zero_lt_one t
        dsimp only at h
        rw [one_smul, one_smul, one_pow, swarmRadRamp_one_of_ge (by norm_num)] at h
        rw [h, show (1 : ℝ) - 63 / 64 * 1 = 1 / 64 by norm_num]
        have hcp : circlePinchMap (1 / 64) (rotAngle2D t torusAntiE0) = rotAngle2D t torusAntiE0 := by
          unfold circlePinchMap; split_ifs with hc
          · dsimp only
            rw [norm_rotAngle2D, norm_torusAntiE0, one_smul, div_one, rotAngle2D_torusAntiE0]
            have h1 : (WithLp.toLp 2 ![-Real.cos t, -Real.sin t] : Euc 2) 1 = -Real.sin t := by simp
            rw [h1, neg_neg, Real.arcsin_sin (by linarith) (by linarith),
              circlePinchAngle_eq_self (by rw [abs_of_nonneg ht0]; exact h34.le)]
          · rfl
        rw [hcp]; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0]
  have hiter : ∀ (k : ℕ) (a : ℝ),
      swarmStepDiskDiffeo2D.toEquiv^[k] (rotAngle2D a torusBaseE0) =
        rotAngle2D ((swarmStepAngleC 1)^[k] a) torusBaseE0 := by
    intro k; induction k with
    | zero => intro a; rfl
    | succ k ih => intro a; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; exact swarmStepDisk2D_on_sphere _
  change (swarmStepDiskDiffeo2D.iterate swarmStepCount).toEquiv (swarmPinchAtE0Disk2D (rotAngle2D t torusBaseE0)) = _
  rw [hpinch, SmoothEucDiffeo.iterate_apply]; exact hiter swarmStepCount _

lemma swFinalA0C3_thetaLift_eq {w₁ : ℝ} (hw : w₁ ∈ Icc (-(3 / 8 : ℝ)) (3 / 8)) :
    swarmPuncDiskDiffeo2D.toEquiv (rotAngle2D (swV3BGlue06ThetaAng w₁) torusAntiE0) =
      rotAngle2D (swFinalA0C3ThetaLift w₁) torusAntiE0 := by
  have hanti (a : ℝ) : rotAngle2D a torusAntiE0 = rotAngle2D (Real.pi + a) torusBaseE0 := by
    ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0, Real.cos_add, Real.sin_add]
  have hpi := Real.pi_gt_three
  rw [hanti, swFinalA0C3_puncDisk_eq_rotBase (by unfold swV3BGlue06ThetaAng; linarith [hw.1])
    (by unfold swV3BGlue06ThetaAng; linarith [hw.2]), hanti]
  congr 1; unfold swFinalA0C3ThetaLift; ring

lemma swFinalA0C3_thetaLift_center : swFinalA0C3ThetaLift (57 / 200) = 0 := by
  have h0 : swV3BGlue06ThetaAng (57 / 200) = 0 := by unfold swV3BGlue06ThetaAng; norm_num
  have hpi := Real.pi_gt_three
  unfold swFinalA0C3ThetaLift swFinalA0C3PuncAng
  rw [h0, add_zero, circlePinchAngle_eq_self (by rw [abs_of_pos (by linarith)]; linarith)]
  have hfix : ∀ k : ℕ, (swarmStepAngleC 1)^[k] Real.pi = Real.pi := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]; unfold swarmStepAngleC
      rw [Real.cos_pi, swarmStepBump_zero_of_le (by norm_num), mul_zero, add_zero]
  rw [hfix, sub_self]

lemma swFinalA0C3_sWall_eq_narrowPinch {ρ w₁ : ℝ} (hw : w₁ ∈ Icc (-(3 / 8 : ℝ)) (3 / 8))
    (hlift : |swFinalA0C3ThetaLift w₁| < 1 / 2) :
    swarmNarrowPinchMap ρ (swarmPuncDiskDiffeo2D.toEquiv (rotAngle2D (swV3BGlue06ThetaAng w₁) torusAntiE0)) =
      rotAngle2D (swFinalA0C3SWall ρ w₁) torusAntiE0 := by
  rw [swFinalA0C3_thetaLift_eq hw]
  set s := swFinalA0C3ThetaLift w₁
  have hpi := Real.pi_gt_three
  have hcos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hlift).1], by linarith [(abs_lt.mp hlift).2]⟩
  have hsin : |Real.sin s| < 7 / 8 := Real.abs_sin_le_abs.trans_lt (by linarith)
  have hcond : (rotAngle2D s torusAntiE0) 0 < 0 ∧
      |(rotAngle2D s torusAntiE0) 1| < 7 / 8 * ‖rotAngle2D s torusAntiE0‖ := by
    rw [norm_rotAngle2D, norm_torusAntiE0, mul_one, rotAngle2D_torusAntiE0]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg]; exact ⟨by linarith, hsin⟩
  unfold swarmNarrowPinchMap; rw [ite_eq_left hcond]; dsimp only
  rw [norm_rotAngle2D, norm_torusAntiE0, one_smul, div_one, rotAngle2D_torusAntiE0]
  have h1 : (WithLp.toLp 2 ![-Real.cos s, -Real.sin s] : Euc 2) 1 = -Real.sin s := by simp
  rw [h1, neg_neg, Real.arcsin_sin (by linarith [(abs_lt.mp hlift).1]) (by linarith [(abs_lt.mp hlift).2]),
    rotAngle2D_torusAntiE0]; rfl

/-- Symmetric wall-capturing interval `(s_mid, Δ_hit, Δ_ok)` strictly inside `(-3/8, 3/8)`. -/
theorem swFinalA0C3_theta_sWall_interval {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) :
    ∃ s_mid Δ_hit Δ_ok : ℝ, 0 < Δ_hit ∧ Δ_hit < Δ_ok ∧
      -(3 / 8 : ℝ) < s_mid - Δ_ok ∧ s_mid + Δ_ok < 3 / 8 ∧
      (∀ w₁ ∈ Icc (s_mid - Δ_ok) (s_mid + Δ_ok),
        |swFinalA0C3ThetaLift w₁| < 1 / 2 ∧ |swFinalA0C3SWall ρ w₁| < 3 / 16) ∧
      (∀ w₁ ∈ Icc (-(3 / 8 : ℝ)) (3 / 8), Δ_hit < |w₁ - s_mid| →
        (⟨rotAngle2D (swV3BGlue06ThetaAng w₁) torusAntiE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩ : BoundaryS1) ∉
          s31cParTorusBadThetaCl ∨
        (∀ s : ℝ, swarmNarrowPinchMap ρ (swarmPuncDiskDiffeo2D.toEquiv (rotAngle2D (swV3BGlue06ThetaAng w₁) torusAntiE0)) =
          rotAngle2D s torusAntiE0 → 1 / 8 < |s|)) := by
  have hpi := Real.pi_gt_three
  have hL_hi : 3 / 8 ≤ swFinalA0C3ThetaLift (3 / 8) := by
    have h1 : swV3BGlue06ThetaAng (3 / 8) = 3 / 8 := by unfold swV3BGlue06ThetaAng; norm_num
    unfold swFinalA0C3ThetaLift swFinalA0C3PuncAng
    rw [h1, circlePinchAngle_eq_self (by rw [abs_of_pos (by linarith)]; linarith)]
    linarith [(swFinalA0C3_stepIter_props swarmStepCount).2.2.1 (Real.pi + 3 / 8)]
  have hL_hi_lt_pi : swFinalA0C3ThetaLift (3 / 8) < Real.pi - 1 / 40 := by
    have h1 : swV3BGlue06ThetaAng (3 / 8) = 3 / 8 := by unfold swV3BGlue06ThetaAng; norm_num
    unfold swFinalA0C3ThetaLift swFinalA0C3PuncAng
    rw [h1, circlePinchAngle_eq_self (by rw [abs_of_pos (by linarith)]; linarith)]
    have hle := (swFinalA0C3_stepIter_props swarmStepCount).2.2.2 (Real.pi + 3 / 8)
    have hNT : (swarmStepCount : ℝ) * swarmStepT = swarmParBeta := by
      unfold swarmStepT; exact mul_div_cancel₀ _ (Nat.cast_pos.mpr swarmStepCount_pos).ne'
    rw [hNT] at hle; unfold swarmParBeta at hle; linarith [swarmParZeroAngle_bounds.2]
  have hL_lo_gt : -(1 / 2 : ℝ) < swFinalA0C3ThetaLift (-(3 / 8)) := by
    have h0 : 0 < Real.pi + swV3BGlue06ThetaAng (-(3 / 8)) := by unfold swV3BGlue06ThetaAng; linarith
    have hmono := strictMono_of_deriv_pos swFinalA0C3PuncAng_deriv_pos
    have hbase : swFinalA0C3PuncAng 0 = swarmParBeta := by
      have h0c : circlePinchAngle (1 / 64) 0 = 0 := by rw [circlePinchAngle_eq_mul (by norm_num)]; ring
      unfold swFinalA0C3PuncAng; rw [h0c]
      have hNT : (swarmStepCount : ℝ) * swarmStepT = swarmParBeta := by
        unfold swarmStepT; exact mul_div_cancel₀ _ (Nat.cast_pos.mpr swarmStepCount_pos).ne'
      have hstep : ∀ k : ℕ, k ≤ swarmStepCount → (swarmStepAngleC 1)^[k] 0 = (k : ℝ) * swarmStepT := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk; rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk)]; unfold swarmStepAngleC
          have hcos_ge : -(974 / 1000 : ℝ) ≤ Real.cos ((k : ℝ) * swarmStepT) := by
            have hlt : (k : ℝ) * swarmStepT < swarmParBeta := by
              have hkc : (k : ℝ) < (swarmStepCount : ℝ) := Nat.cast_lt.mpr hk
              nlinarith [swarmStepT_pos]
            have hhi : (k : ℝ) * swarmStepT ≤ Real.pi - 2 / 5 := by linarith [swarmParBeta_bounds.2]
            have hnn : 0 ≤ (k : ℝ) * swarmStepT := mul_nonneg (Nat.cast_nonneg k) swarmStepT_pos.le
            have hcos1 := Real.strictAntiOn_cos.antitoneOn ⟨hnn, by linarith⟩ ⟨by linarith, by linarith⟩ hhi
            rw [Real.cos_pi_sub] at hcos1
            have hcos2 : Real.cos (2 / 5 : ℝ) = 1 - 2 * Real.sin (1 / 5) ^ 2 := by
              have h := Real.cos_two_mul' (1 / 5 : ℝ)
              rw [show 2 * (1 / 5 : ℝ) = 2 / 5 by norm_num] at h
              linarith [Real.sin_sq_add_cos_sq (1 / 5 : ℝ)]
            have hsin15 : (1 / 5 : ℝ) - (1 / 5 : ℝ) ^ 3 / 6 < Real.sin (1 / 5) := Real.sin_gt_sub_cube (by norm_num)
            nlinarith [hcos1, hcos2, hsin15]
          rw [swarmStepBump_one_of_ge hcos_ge]; push_cast; ring
      rw [hstep swarmStepCount le_rfl, hNT]
    unfold swFinalA0C3ThetaLift; linarith [hmono h0, swarmParBeta_bounds.1]
  have hL_lo : swFinalA0C3ThetaLift (-(3 / 8)) < -(1 / 4 : ℝ) := by
    have hnot := swFinalGroupA0B_goodTheta_of_ge_three_eighths (s := -(3 / 8)) (by norm_num) (by norm_num)
    by_contra hge; push Not at hge
    have hle0 : swFinalA0C3ThetaLift (-(3 / 8)) ≤ 0 := by
      rw [← swFinalA0C3_thetaLift_center]; exact swFinalA0C3ThetaLift_strictMono.monotone (by norm_num)
    apply hnot; change _ ≤ 0 ∧ |_| ≤ Real.sin (1 / 4)
    rw [swFinalA0C3_thetaLift_eq (by norm_num), rotAngle2D_torusAntiE0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg]
    refine ⟨by linarith [Real.cos_nonneg_of_mem_Icc (x := swFinalA0C3ThetaLift (-(3 / 8))) ⟨by linarith, by linarith⟩], ?_⟩
    rw [abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le hle0 (by linarith)), ← Real.sin_neg]
    exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hS0 : swFinalA0C3SWall ρ (57 / 200) = 0 := by
    unfold swFinalA0C3SWall; rw [swFinalA0C3_thetaLift_center, swarmNarrowPinchAngle_eq_mul (by norm_num), mul_zero]
  have hS_mono : StrictMono (swFinalA0C3SWall ρ) := swFinalA0C3SWall_strictMono hρ0 (by linarith)
  obtain ⟨a₀, ⟨ha0_lo, ha0_hi⟩, ha0_eq⟩ := intermediate_value_Icc (by norm_num : -(3 / 8 : ℝ) ≤ 57 / 200)
    swFinalA0C3ThetaLift_contDiff.continuous.continuousOn
    (show -(1 / 4 : ℝ) ∈ Icc (swFinalA0C3ThetaLift (-(3 / 8))) (swFinalA0C3ThetaLift (57 / 200)) from
      ⟨hL_lo.le, by rw [swFinalA0C3_thetaLift_center]; norm_num⟩)
  obtain ⟨b₀, ⟨hb0_lo, hb0_hi⟩, hb0_eq⟩ := intermediate_value_Icc (by norm_num : (57 / 200 : ℝ) ≤ 3 / 8)
    swFinalA0C3ThetaLift_contDiff.continuous.continuousOn
    (show (1 / 4 : ℝ) ∈ Icc (swFinalA0C3ThetaLift (57 / 200)) (swFinalA0C3ThetaLift (3 / 8)) from
      ⟨by rw [swFinalA0C3_thetaLift_center]; norm_num, by linarith⟩)
  have ha0_gt : -(3 / 8 : ℝ) < a₀ := lt_of_le_of_ne ha0_lo (fun h => by rw [← h] at ha0_eq; linarith)
  have ha0_lt : a₀ < 57 / 200 := lt_of_le_of_ne ha0_hi (fun h => by rw [h, swFinalA0C3_thetaLift_center] at ha0_eq; norm_num at ha0_eq)
  have hb0_gt : 57 / 200 < b₀ := lt_of_le_of_ne hb0_lo (fun h => by rw [← h, swFinalA0C3_thetaLift_center] at hb0_eq; norm_num at hb0_eq)
  have hb0_lt : b₀ < 3 / 8 := lt_of_le_of_ne hb0_hi (fun h => by rw [h] at hb0_eq; linarith)
  have hEx1 : ∃ w₁ : ℝ, a₀ ≤ w₁ ∧ w₁ < 57 / 200 ∧ -(1 / 8 : ℝ) ≤ swFinalA0C3SWall ρ w₁ ∧
      (∀ t ∈ Icc (-(3 / 8 : ℝ)) (3 / 8), t < w₁ →
        swFinalA0C3ThetaLift t < -(1 / 4) ∨ (|swFinalA0C3ThetaLift t| < 1 / 2 ∧ swFinalA0C3SWall ρ t < -(1 / 8))) := by
    by_cases h1 : swFinalA0C3SWall ρ a₀ ≤ -(1 / 8)
    · obtain ⟨w₁, ⟨hw1a, hw1c⟩, hw1eq⟩ := intermediate_value_Icc ha0_lt.le
        (swFinalA0C3SWall_contDiff ρ).continuous.continuousOn ⟨h1, by rw [hS0]; norm_num⟩
      have hw1_lt : w₁ < 57 / 200 := lt_of_le_of_ne hw1c (fun h => by rw [h, hS0] at hw1eq; norm_num at hw1eq)
      refine ⟨w₁, hw1a, hw1_lt, hw1eq.ge, fun t _ ht => ?_⟩
      by_cases hta : t < a₀
      · exact Or.inl (by rw [← ha0_eq]; exact swFinalA0C3ThetaLift_strictMono hta)
      · push Not at hta
        have htl : |swFinalA0C3ThetaLift t| < 1 / 2 := abs_lt.mpr
          ⟨by linarith [swFinalA0C3ThetaLift_strictMono.monotone hta],
           by linarith [swFinalA0C3ThetaLift_strictMono (ht.trans hw1_lt), swFinalA0C3_thetaLift_center]⟩
        exact Or.inr ⟨htl, by rw [← hw1eq]; exact hS_mono ht⟩
    · push Not at h1
      exact ⟨a₀, le_rfl, ha0_lt, h1.le, fun t _ ht => Or.inl (by rw [← ha0_eq]; exact swFinalA0C3ThetaLift_strictMono ht)⟩
  have hEx2 : ∃ w₂ : ℝ, 57 / 200 < w₂ ∧ w₂ ≤ b₀ ∧ swFinalA0C3SWall ρ w₂ ≤ 1 / 8 ∧
      (∀ t ∈ Icc (-(3 / 8 : ℝ)) (3 / 8), w₂ < t →
        (1 / 4 : ℝ) < swFinalA0C3ThetaLift t ∨ (|swFinalA0C3ThetaLift t| < 1 / 2 ∧ (1 / 8 : ℝ) < swFinalA0C3SWall ρ t)) := by
    by_cases h2 : (1 / 8 : ℝ) ≤ swFinalA0C3SWall ρ b₀
    · obtain ⟨w₂, ⟨hw2c, hw2b⟩, hw2eq⟩ := intermediate_value_Icc hb0_gt.le
        (swFinalA0C3SWall_contDiff ρ).continuous.continuousOn ⟨by rw [hS0]; norm_num, h2⟩
      have hw2_gt : 57 / 200 < w₂ := lt_of_le_of_ne hw2c (fun h => by rw [← h, hS0] at hw2eq; norm_num at hw2eq)
      refine ⟨w₂, hw2_gt, hw2b, hw2eq.le, fun t _ ht => ?_⟩
      by_cases htb : b₀ < t
      · exact Or.inl (by rw [← hb0_eq]; exact swFinalA0C3ThetaLift_strictMono htb)
      · push Not at htb
        have htl : |swFinalA0C3ThetaLift t| < 1 / 2 := abs_lt.mpr
          ⟨by linarith [swFinalA0C3ThetaLift_strictMono (hw2_gt.trans ht), swFinalA0C3_thetaLift_center],
           by linarith [swFinalA0C3ThetaLift_strictMono.monotone htb]⟩
        exact Or.inr ⟨htl, by rw [← hw2eq]; exact hS_mono ht⟩
    · push Not at h2
      exact ⟨b₀, hb0_gt, le_rfl, h2.le, fun t _ ht => Or.inl (by rw [← hb0_eq]; exact swFinalA0C3ThetaLift_strictMono ht)⟩
  obtain ⟨w₁, hw1_a, hw1_c, hw1_S, hw1_out⟩ := hEx1
  obtain ⟨w₂, hw2_c, hw2_b, hw2_S, hw2_out⟩ := hEx2
  let O : Set ℝ := {t : ℝ | t ∈ Ioo (-(3 / 8 : ℝ)) (3 / 8) ∧ |swFinalA0C3ThetaLift t| < 1 / 2 ∧ |swFinalA0C3SWall ρ t| < 3 / 16}
  have hO_open : IsOpen O := isOpen_Ioo.inter
    ((isOpen_lt swFinalA0C3ThetaLift_contDiff.continuous.abs continuous_const).inter
      (isOpen_lt (swFinalA0C3SWall_contDiff ρ).continuous.abs continuous_const))
  have hw1_O : w₁ ∈ O := ⟨⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith [swFinalA0C3ThetaLift_strictMono.monotone hw1_a],
      by linarith [swFinalA0C3ThetaLift_strictMono hw1_c, swFinalA0C3_thetaLift_center]⟩,
    abs_lt.mpr ⟨by linarith, by linarith [hS_mono hw1_c]⟩⟩
  have hw2_O : w₂ ∈ O := ⟨⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith [swFinalA0C3ThetaLift_strictMono hw2_c, swFinalA0C3_thetaLift_center],
      by linarith [swFinalA0C3ThetaLift_strictMono.monotone hw2_b]⟩,
    abs_lt.mpr ⟨by linarith [hS_mono hw2_c], by linarith⟩⟩
  obtain ⟨δ₁, hδ10, hδ1O⟩ := Metric.isOpen_iff.mp hO_open w₁ hw1_O
  obtain ⟨δ₂, hδ20, hδ2O⟩ := Metric.isOpen_iff.mp hO_open w₂ hw2_O
  let δ : ℝ := min δ₁ δ₂ / 2
  have hδ0 : 0 < δ := half_pos (lt_min hδ10 hδ20)
  have hlo_O : w₁ - δ ∈ O := hδ1O (by
    rw [Metric.mem_ball, Real.dist_eq, show (w₁ - δ) - w₁ = -δ by ring, abs_neg, abs_of_pos hδ0]
    dsimp only [δ]; linarith [min_le_left δ₁ δ₂])
  have hhi_O : w₂ + δ ∈ O := hδ2O (by
    rw [Metric.mem_ball, Real.dist_eq, show (w₂ + δ) - w₂ = δ by ring, abs_of_pos hδ0]
    dsimp only [δ]; linarith [min_le_right δ₁ δ₂])
  refine ⟨(w₁ + w₂) / 2, (w₂ - w₁) / 2, (w₂ - w₁) / 2 + δ, by linarith, by linarith,
    by linarith [hlo_O.1.1], by linarith [hhi_O.1.2], fun t ht => ?_, fun t ht hout => ?_⟩
  · have ht1 : w₁ - δ ≤ t := by linarith [ht.1]
    have ht2 : t ≤ w₂ + δ := by linarith [ht.2]
    exact ⟨abs_lt.mpr ⟨by linarith [(abs_lt.mp hlo_O.2.1).1, swFinalA0C3ThetaLift_strictMono.monotone ht1],
        by linarith [(abs_lt.mp hhi_O.2.1).2, swFinalA0C3ThetaLift_strictMono.monotone ht2]⟩,
      abs_lt.mpr ⟨by linarith [(abs_lt.mp hlo_O.2.2).1, hS_mono.monotone ht1],
        by linarith [(abs_lt.mp hhi_O.2.2).2, hS_mono.monotone ht2]⟩⟩
  · have hcase : t < w₁ ∨ w₂ < t := by
      rcases lt_or_gt_of_ne (show t ≠ (w₁ + w₂) / 2 from fun h => by rw [h, sub_self, abs_zero] at hout; linarith) with h | h
      · left; rw [abs_of_neg (sub_neg.mpr h)] at hout; linarith
      · right; rw [abs_of_pos (sub_pos.mpr h)] at hout; linarith
    have hnot_bad_of_lt : swFinalA0C3ThetaLift t < -(1 / 4) →
        (⟨rotAngle2D (swV3BGlue06ThetaAng t) torusAntiE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩ : BoundaryS1) ∉ s31cParTorusBadThetaCl := by
      intro hlt hmem
      have hgt_neg_half : -(1 / 2 : ℝ) < swFinalA0C3ThetaLift t :=
        lt_of_lt_of_le hL_lo_gt (swFinalA0C3ThetaLift_strictMono.monotone ht.1)
      have hsin_le := hmem.2; rw [swFinalA0C3_thetaLift_eq ht, rotAngle2D_torusAntiE0] at hsin_le
      change |-Real.sin (swFinalA0C3ThetaLift t)| ≤ Real.sin (1 / 4) at hsin_le
      rw [abs_neg, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)), ← Real.sin_neg] at hsin_le
      have hstrict := Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (show (1 / 4 : ℝ) < -swFinalA0C3ThetaLift t by linarith)
      linarith
    have hnot_bad_of_gt : (1 / 4 : ℝ) < swFinalA0C3ThetaLift t →
        (⟨rotAngle2D (swV3BGlue06ThetaAng t) torusAntiE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩ : BoundaryS1) ∉ s31cParTorusBadThetaCl := by
      intro hgt hmem
      have hlt_pi : swFinalA0C3ThetaLift t < Real.pi - 1 / 40 :=
        lt_of_le_of_lt (swFinalA0C3ThetaLift_strictMono.monotone ht.2) hL_hi_lt_pi
      by_cases hhalf : swFinalA0C3ThetaLift t ≤ Real.pi / 2
      · have hsin_le := hmem.2; rw [swFinalA0C3_thetaLift_eq ht, rotAngle2D_torusAntiE0] at hsin_le
        change |-Real.sin (swFinalA0C3ThetaLift t)| ≤ Real.sin (1 / 4) at hsin_le
        rw [abs_neg, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))] at hsin_le
        have hstrict := Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, hhalf⟩ hgt
        linarith
      · push Not at hhalf
        have h0_le := hmem.1; rw [swFinalA0C3_thetaLift_eq ht, rotAngle2D_torusAntiE0] at h0_le
        simp only [Matrix.cons_val_zero] at h0_le
        have hcos_neg : Real.cos (swFinalA0C3ThetaLift t) < 0 := by
          have := Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hhalf
          rwa [Real.cos_pi_div_two] at this
        linarith
    have hS_clear : |swFinalA0C3ThetaLift t| < 1 / 2 → 1 / 8 < |swFinalA0C3SWall ρ t| →
        ∀ s : ℝ, swarmNarrowPinchMap ρ (swarmPuncDiskDiffeo2D.toEquiv (rotAngle2D (swV3BGlue06ThetaAng t) torusAntiE0)) =
          rotAngle2D s torusAntiE0 → 1 / 8 < |s| := by
      intro htl hS_gt s hsEq
      rw [swFinalA0C3_sWall_eq_narrowPinch ht htl] at hsEq
      have hS_lt1 : |swFinalA0C3SWall ρ t| < 1 := by
        have h1 : swFinalA0C3SWall ρ t ≤ swFinalA0C3ThetaLift t ∨ swFinalA0C3ThetaLift t ≤ swFinalA0C3SWall ρ t := le_total _ _
        have hb := swFinalA0C3ThetaLift t
        have hsw_lo : -(1 / 2 : ℝ) < swFinalA0C3SWall ρ t := by
          rw [← swarmNarrowPinchAngle_eq_self (lam := ρ) (s := -(1 / 2 : ℝ)) (by norm_num)]
          exact swarmNarrowPinchAngle_strictMono hρ0 (by linarith) (abs_lt.mp htl).1
        have hsw_hi : swFinalA0C3SWall ρ t < 1 / 2 := by
          rw [← swarmNarrowPinchAngle_eq_self (lam := ρ) (s := (1 / 2 : ℝ)) (by norm_num)]
          exact swarmNarrowPinchAngle_strictMono hρ0 (by linarith) (abs_lt.mp htl).2
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      by_contra hle; push Not at hle
      have hsin : Real.sin (swFinalA0C3SWall ρ t) = Real.sin s := by
        have h := congrArg (fun v : Euc 2 => v 1) hsEq
        simpa [rotAngle2D_torusAntiE0] using h
      have hEqs : swFinalA0C3SWall ρ t = s := Real.strictMonoOn_sin.injOn
        ⟨by linarith [(abs_lt.mp hS_lt1).1], by linarith [(abs_lt.mp hS_lt1).2]⟩
        ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩ hsin
      rw [hEqs] at hS_gt; linarith
    rcases hcase with hlt | hgt
    · rcases hw1_out t ht hlt with h1 | ⟨h2, h3⟩
      · exact Or.inl (hnot_bad_of_lt h1)
      · exact Or.inr (hS_clear h2 (by rw [abs_of_neg (by linarith)]; linarith))
    · rcases hw2_out t ht hgt with h1 | ⟨h2, h3⟩
      · exact Or.inl (hnot_bad_of_gt h1)
      · exact Or.inr (hS_clear h2 (by rw [abs_of_pos (by linarith)]; linarith))

end BPartnerThetaLift


#print axioms Poincare4DModern.Core.swFinalA0C3_theta_sWall_interval

end Poincare4DModern.Core
