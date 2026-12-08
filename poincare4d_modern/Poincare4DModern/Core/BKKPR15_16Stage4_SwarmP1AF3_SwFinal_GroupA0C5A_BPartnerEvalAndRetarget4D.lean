/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C4_BPartnerNeckWallPatch4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B4_CartesianDropAndSlow4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA4_UnifiedABPerCrossingPack4D

/-! # Group A0C5A: Context Retargeting & B-Partner `Φ_sub` → `swarmParTorusMap` Evaluation -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section RetargetAndModelEval

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Retarget a `SwFinalA0C4PatchCtx` to any `(q₂, k₂)` without changing `u_star`, `R_bad_u`, or `ε_y`. -/
def swFinalA0C5_retarget_ctx {κ : Type} {l : κ} {sgn : Bool} {α ρ c_tot t_p : ℝ}
    {q₁ : Euc 2} {k₁ : ℝ} (C : SwFinalA0C4PatchCtx κ l sgn α ρ c_tot t_p q₁ k₁)
    (q₂ : Euc 2) (k₂ : ℝ) : SwFinalA0C4PatchCtx κ l sgn α ρ c_tot t_p q₂ k₂ where
  s_mid := C.s_mid
  Δ_hit := C.Δ_hit
  Δ_ok := C.Δ_ok
  u_star := C.u_star
  δ_p := C.δ_p
  δ_n := C.δ_n
  ε_y := C.ε_y
  θ₀ := C.θ₀
  hΔh0 := C.hΔh0
  hΔho := C.hΔho
  hlo_38 := C.hlo_38
  hhi_38 := C.hhi_38
  hOk_bd := C.hOk_bd
  hOut_bd := C.hOut_bd
  hus_band := C.hus_band
  hus_z := C.hus_z
  hus_root := C.hus_root
  hus_uniq := C.hus_uniq
  hδp0 := C.hδp0
  hδn0 := C.hδn0
  hδp_sub := C.hδp_sub
  hδn_sub := C.hδn_sub
  hru_cd_p := C.hru_cd_p
  hru_cd_n := C.hru_cd_n
  hg1_cd_p := C.hg1_cd_p
  hg1_cd_n := C.hg1_cd_n
  hru_anti_p := C.hru_anti_p
  hru_anti_n := C.hru_anti_n
  hδp_prop := C.hδp_prop
  hδn_prop := C.hδn_prop
  hεy0 := C.hεy0
  hεy_le := C.hεy_le
  hεy_δ := C.hεy_δ
  hεy_band := C.hεy_band
  hθ₀ := C.hθ₀

/-- Evaluate a B-partner `Φ_sub` at `![0, u0/(9*ρ_s), z₂(y), w₃(y)]` into the exact `swarmParTorusMap` model. -/
lemma swFinalA0C5_bPartner_eval_eq_model
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g} {l : Qv.Q.S.κ} {sgn : Bool}
    {α ρ c_tot t_p lam : ℝ} {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32}
    {Φ_sub : Euc4 → M} (hc0 : 0 < c_tot) (_hc16 : c_tot ≤ 1 / 16)
    (hΦ_eval : ∀ (s₁ s₂ r_v : ℝ) (u_dir : Euc 2), 3 / 4 ≤ r_v → ‖u_dir‖ = 1 →
      Φ_sub (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_dir)) =
        (S1.t k).torusMap j (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
          (rotAngle2D (lam * s₁) (rotAngle2D t_p torusBaseE0))
          ((1 + c_tot * (r_v - 1)) • tgReflX2D false u_dir)))
    (hTor_eq : ∀ (θ φ : BoundaryS1) (v : Euc 2),
      (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
      ‖v‖ < 1 + c_tot →
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) =
        (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap (torusThickMap θ.1 φ.1 v))
    (_htp_lo : -(5 / 4 : ℝ) ≤ t_p) (htp_hi : t_p ≤ -(3 / 4))
    (u₀ y : ℝ) (hz : swFinalA0C4Z2 y ∈ Ioo (147 / 128 : ℝ) (148 / 128))
    (hw_hi : |swFinalA0C4W3 y| ≤ swFinalA0C4Z2 y) :
    Φ_sub (WithLp.toLp 2 ![0, u₀ / (9 * swFinalA0C4RhoS), swFinalA0C4Z2 y, swFinalA0C4W3 y]) =
      (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusThickMap
        (rotAngle2D (swV3BGlue06ThetaAng (u₀ / (9 * swFinalA0C4RhoS))) torusAntiE0)
        (rotAngle2D t_p torusBaseE0) (swFinalA0C4V c_tot y))) := by
  set z₂ := swFinalA0C4Z2 y
  set w₃ := swFinalA0C4W3 y
  set rv := Real.sqrt (z₂ ^ 2 + w₃ ^ 2)
  have hrv_sq : rv ^ 2 = z₂ ^ 2 + w₃ ^ 2 := Real.sq_sqrt (by positivity)
  have hrv_gt1 : 1 < rv := by nlinarith [Real.sqrt_nonneg (z₂ ^ 2 + w₃ ^ 2), hz.1, sq_nonneg w₃]
  have hrv_lt2 : rv < 2 := by
    have hw2 : w₃ ^ 2 ≤ z₂ ^ 2 := by rw [← sq_abs w₃]; nlinarith [abs_nonneg w₃, hz.1, hw_hi]
    nlinarith [Real.sqrt_nonneg (z₂ ^ 2 + w₃ ^ 2), hz.1, hz.2, hw2]
  have hrv_pos : 0 < rv := by linarith
  let u_dir : Euc 2 := WithLp.toLp 2 ![z₂ / rv, w₃ / rv]
  have hu_n : ‖u_dir‖ = 1 := by
    have hsq : ‖u_dir‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [u_dir, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      field_simp [hrv_pos.ne']; linarith [hrv_sq]
    nlinarith [norm_nonneg u_dir]
  have hw_eq : (WithLp.toLp 2 ![0, u₀ / (9 * swFinalA0C4RhoS), z₂, w₃] : Euc4) =
      euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₀ / (9 * swFinalA0C4RhoS)], rv • u_dir) := by
    ext i; fin_cases i
    · rfl
    · rfl
    · change z₂ = rv * (z₂ / rv); field_simp [hrv_pos.ne']
    · change w₃ = rv * (w₃ / rv); field_simp [hrv_pos.ne']
  rw [hw_eq, hΦ_eval 0 (u₀ / (9 * swFinalA0C4RhoS)) rv u_dir (by linarith) hu_n]
  have hrot0 : rotAngle2D (lam * 0) (rotAngle2D t_p torusBaseE0) = rotAngle2D t_p torusBaseE0 := by
    rw [mul_zero]; ext i; fin_cases i <;> simp [rotAngle2D]
  have hv_eq : (1 + c_tot * (rv - 1)) • tgReflX2D false u_dir = swFinalA0C4V c_tot y := by
    ext i; fin_cases i
    · change (1 + c_tot * (rv - 1)) * -(z₂ / rv) = -((1 + c_tot * (rv - 1)) * (z₂ / rv)); ring
    · rfl
  rw [hrot0, hv_eq]
  let θ_v : BoundaryS1 := ⟨rotAngle2D (swV3BGlue06ThetaAng (u₀ / (9 * swFinalA0C4RhoS))) torusAntiE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
  let φ_v : BoundaryS1 := ⟨rotAngle2D t_p torusBaseE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
  have hQ_gt : (7 / 16 : ℝ) ^ 2 < ‖(θ_v : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ_v : Euc 2) - torusBaseE0‖ ^ 2 := by
    have hsin_le : Real.sin t_p ≤ -(1 / 2 : ℝ) := by
      have h1 : (3 / 4 : ℝ) - (3 / 4) ^ 3 / 6 < Real.sin (3 / 4) := Real.sin_gt_sub_cube (by norm_num)
      have h2 := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (show (3 / 4 : ℝ) ≤ -t_p by linarith)
      rw [Real.sin_neg] at h2; linarith
    have h1 : (φ_v.1 - torusBaseE0) 1 = Real.sin t_p := by simp [φ_v, rotAngle2D, torusBaseE0]
    have hsq := EuclideanSpace.norm_sq_eq (φ_v.1 - torusBaseE0)
    rw [Fin.sum_univ_two, h1] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
    nlinarith [sq_nonneg ((φ_v.1 - torusBaseE0) 0), sq_nonneg ‖(θ_v : Euc 2) - torusBaseE0‖]
  have hvn : ‖swFinalA0C4V c_tot y‖ < 1 + c_tot := by
    rw [← hv_eq, norm_smul, Real.norm_of_nonneg (by nlinarith), tgReflX2D_norm, hu_n, mul_one]; nlinarith
  exact hTor_eq θ_v φ_v (swFinalA0C4V c_tot y) hQ_gt hvn

end RetargetAndModelEval

#print axioms Poincare4DModern.Core.swFinalA0C5_retarget_ctx
#print axioms Poincare4DModern.Core.swFinalA0C5_bPartner_eval_eq_model

end Poincare4DModern.Core
