/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C4_BPartnerNeckWallPatch4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B4_CartesianDropAndSlow4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B5A_WallShrinkAndHelpers4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA3_CollarAndRadiiFields4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Group A0B5B1: Per-Crossing B-Partner Patch Bundle & Parallel-Torus Evaluation Helpers -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section BPartnerCrossingPack

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

lemma swA0B5B_disj_ball_dist {a b : Euc 2} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hDisj : Disjoint (Metric.ball a r₁) (Metric.ball b r₂)) : r₁ + r₂ ≤ ‖a - b‖ := by
  by_contra hlt; push Not at hlt
  have hs : 0 < r₁ + r₂ := add_pos hr₁ hr₂
  let z : Euc 2 := (r₂ / (r₁ + r₂)) • a + (r₁ / (r₁ + r₂)) • b
  have hz1 : z - a = (r₁ / (r₁ + r₂)) • (b - a) := by
    ext k; simp only [z, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hs.ne']; ring
  have hz2 : z - b = (r₂ / (r₁ + r₂)) • (a - b) := by
    ext k; simp only [z, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hs.ne']; ring
  have hm1 : z ∈ Metric.ball a r₁ := by
    rw [Metric.mem_ball, dist_eq_norm, hz1, norm_smul, Real.norm_of_nonneg (div_pos hr₁ hs).le, norm_sub_rev]
    exact (div_mul_eq_mul_div _ _ _).trans_lt ((div_lt_iff₀ hs).mpr (by nlinarith))
  have hm2 : z ∈ Metric.ball b r₂ := by
    rw [Metric.mem_ball, dist_eq_norm, hz2, norm_smul, Real.norm_of_nonneg (div_pos hr₂ hs).le]
    exact (div_mul_eq_mul_div _ _ _).trans_lt ((div_lt_iff₀ hs).mpr (by nlinarith))
  exact Set.disjoint_left.mp hDisj hm1 hm2

lemma swA0B5B_rotAngle_t_far_baseE0 {t : ℝ} (hlo : -(5 / 4 : ℝ) ≤ t) (hhi : t ≤ -(3 / 4)) :
    (7 / 16 : ℝ) ^ 2 < ‖rotAngle2D t torusBaseE0 - torusBaseE0‖ ^ 2 := by
  have hsq : ‖rotAngle2D t torusBaseE0 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos (-t) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, rotAngle2D_torusBaseE0]
    simp only [torusBaseE0, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, Real.cos_neg]
    have hs := Real.sin_sq_add_cos_sq t; nlinarith
  rw [hsq]
  have hcos_le : Real.cos (-t) ≤ Real.sqrt 3 / 2 := by
    rw [← Real.cos_pi_div_six]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith, by linarith [Real.pi_gt_three]⟩
      (by linarith [Real.pi_lt_four])
  have hsq3 : Real.sqrt 3 < 463 / 256 := by
    have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  linarith

private lemma a0b5b1_rotAngle2D_zero (v : Euc 2) : rotAngle2D 0 v = v := by
  ext i; fin_cases i <;> simp [rotAngle2D]

lemma swA0B5B_bPartner_eval_eq {Sel : Extra05EPunctureSelection G}
    {p : S2BPuncIdx Sel} {l : Qv.Q.S.κ} {sgn : Bool} {α ρ c_tot t_p lam : ℝ}
    {Φ_sub : Euc4 → M}
    (hΦ_eval : ∀ (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
      Φ_sub (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0) (rotAngle2D (lam * s₁) (rotAngle2D t_p torusBaseE0))
          ((1 + c_tot * (r_v - 1)) • tgReflX2D false u)))
    (hPar_eq : ∀ (θ φ : BoundaryS1) (v : Euc 2),
      (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
      ‖v‖ ≤ 1 + c_tot →
      (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap θ.1 φ.1 v) =
        (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v)))
    (hc0 : 0 < c_tot) (htlo : -(5 / 4 : ℝ) ≤ t_p) (hthi : t_p ≤ -(3 / 4))
    (s₂ y : ℝ) (hz : swFinalA0C4Z2 y ∈ Ioo (147 / 128 : ℝ) (148 / 128))
    (hw_le : |swFinalA0C4W3 y| ≤ swFinalA0C4Z2 y) :
    Φ_sub (WithLp.toLp 2 ![0, s₂, swFinalA0C4Z2 y, swFinalA0C4W3 y]) =
      (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusThickMap
        (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0) (rotAngle2D t_p torusBaseE0)
        (swFinalA0C4V c_tot y))) := by
  set z₂ := swFinalA0C4Z2 y; set w₃ := swFinalA0C4W3 y
  set r_v := Real.sqrt (z₂ ^ 2 + w₃ ^ 2)
  have hrv_sq : r_v ^ 2 = z₂ ^ 2 + w₃ ^ 2 := Real.sq_sqrt (by positivity)
  have hrv_gt1 : 1 < r_v := by nlinarith [Real.sqrt_nonneg (z₂ ^ 2 + w₃ ^ 2), hz.1, sq_nonneg w₃]
  have hrv_lt2 : r_v < 2 := by
    have hw2 : w₃ ^ 2 ≤ z₂ ^ 2 := by rw [← sq_abs w₃]; nlinarith [abs_nonneg w₃, hz.1, hw_le]
    nlinarith [Real.sqrt_nonneg (z₂ ^ 2 + w₃ ^ 2), hrv_sq, hz.1, hz.2, hw2]
  let u_v : Euc 2 := WithLp.toLp 2 ![z₂ / r_v, w₃ / r_v]
  have huv_n : ‖u_v‖ = 1 := by
    have hsq : ‖u_v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [u_v, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      field_simp [(by linarith : r_v ≠ 0)]; linarith [hrv_sq]
    nlinarith [norm_nonneg u_v]
  have hvec_eq : WithLp.toLp 2 ![0, s₂, z₂, w₃] = euc2ProdToEuc4 (WithLp.toLp 2 ![0, s₂], r_v • u_v) := by
    ext k; fin_cases k <;> simp [euc2ProdToEuc4, u_v] <;> field_simp [(by linarith : r_v ≠ 0)]
  have hV_eq : (1 + c_tot * (r_v - 1)) • tgReflX2D false u_v = swFinalA0C4V c_tot y := by
    ext k; fin_cases k <;> simp [swFinalA0C4V, tgReflX2D, u_v, z₂, w₃, r_v]
  have hV_norm : ‖swFinalA0C4V c_tot y‖ ≤ 1 + c_tot := by
    rw [← hV_eq, norm_smul, Real.norm_of_nonneg (by nlinarith)]
    have htn : ‖tgReflX2D false u_v‖ = 1 := by
      have hsq : ‖tgReflX2D false u_v‖ ^ 2 = ‖u_v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [tgReflX2D, Real.norm_eq_abs, sq_abs]
      rw [huv_n] at hsq; nlinarith [norm_nonneg (tgReflX2D false u_v)]
    rw [htn, mul_one]; nlinarith
  rw [hvec_eq, hΦ_eval 0 s₂ r_v u_v (by linarith) huv_n, mul_zero, a0b5b1_rotAngle2D_zero, hV_eq]
  let θB : BoundaryS1 := ⟨rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
  let φB : BoundaryS1 := ⟨rotAngle2D t_p torusBaseE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
  exact hPar_eq θB φB (swFinalA0C4V c_tot y)
    (lt_of_lt_of_le (swA0B5B_rotAngle_t_far_baseE0 htlo hthi) (by nlinarith [sq_nonneg ‖(θB : Euc 2) - torusBaseE0‖]))
    hV_norm

/-- Named per-crossing `GroupA0C4` patch spec (pure `Prop`, zero elaboration overhead). -/
structure SwFinalA0B5BCrossingSpec (Sel : Extra05EPunctureSelection G)
    (c_tot t_p : S2BPuncIdx Sel → ℝ) (kOf : S2BPuncIdx Sel → ℝ) (p : S2BPuncIdx Sel)
    (us rs ey : ℝ) (D2 : SwFinalA0CWallPatchData Qv.Q.S.κ) : Prop where
  hus_lo : 1 / 256 < us
  hus_hi : us < 3 / 256
  hrs0 : 0 < rs
  hrs_lt : rs < 1 / 1024
  hey0 : 0 < ey
  hey_le : ey ≤ 1 / 2
  hlo_in : 1 / 256 < us - ey * rs
  hhi_in : us + ey * rs < 3 / 256
  hm : swFinalGroupA4IsB Sel p = true → D2.m = 2
  hr_ord : swFinalGroupA4IsB Sel p = true → ∀ i, 0 < D2.r_bad i ∧ D2.r_bad i < D2.R_mid i ∧ D2.R_mid i < D2.R_out i ∧ D2.R_out i < D2.R_bad i
  hw_in_k : swFinalGroupA4IsB Sel p = true → ∀ i, ‖D2.w i - p.2.1.1‖ + D2.R_bad i < kOf p * (1 / 64)
  hw_disj : swFinalGroupA4IsB Sel p = true → Pairwise fun i₁ i₂ : Fin D2.m => D2.R_bad i₁ + D2.R_bad i₂ < ‖D2.w i₁ - D2.w i₂‖
  hw_col : swFinalGroupA4IsB Sel p = true → ∀ i (c_pm : Euc 2), c_pm 1 = 0 →
    D2.R_bad i + kOf p * ((1 + 1 / 512) * (17 / 16) * swFinalA0C4RhoS) < ‖D2.w i - (p.2.1.1 + kOf p • c_pm)‖
  hpar_bd : swFinalGroupA4IsB Sel p = true → ∀ i, |D2.θ_of i| ≤ 3 / 4 ∧ D2.e_of i ≠ 0 ∧ |D2.e_of i| ≤ 1 / 4 ∧ 0 < D2.ε_n i ∧ 0 < D2.r_n i
  hΦ2_cd : swFinalGroupA4IsB Sel p = true → ∀ i, ContDiffOn ℝ ∞ (fun u' : Euc 2 => (WithLp.toLp 2 ![D2.ru_of i u', D2.ww_of i u'] : Euc 2)) (Metric.ball (D2.w i) (D2.R_out i))
  hΦ2_bij : swFinalGroupA4IsB Sel p = true → ∀ i, ∀ u' ∈ Metric.ball (D2.w i) (D2.R_out i),
    Function.Bijective (fderiv ℝ (fun u' : Euc 2 => (WithLp.toLp 2 ![D2.ru_of i u', D2.ww_of i u'] : Euc 2)) u')
  hΦ2_inj : swFinalGroupA4IsB Sel p = true → ∀ i, Set.InjOn (fun u' : Euc 2 => (WithLp.toLp 2 ![D2.ru_of i u', D2.ww_of i u'] : Euc 2)) (Metric.ball (D2.w i) (D2.R_out i))
  hg₀_cd : swFinalGroupA4IsB Sel p = true → ∀ i, ContDiffOn ℝ ∞ (D2.g₀_of i) (Metric.ball (D2.w i) (D2.R_out i))
  hg₁_cd : swFinalGroupA4IsB Sel p = true → ∀ i, ContDiffOn ℝ ∞ (D2.g₁_of i) (Metric.ball (D2.w i) (D2.R_out i))
  hbox : swFinalGroupA4IsB Sel p = true → ∀ i, ∀ u' ∈ Metric.ball (D2.w i) (D2.R_out i),
    0 < D2.ru_of i u' ∧ D2.ru_of i u' < 3 / 2 ∧ |D2.ww_of i u'| < 2 ∧
    |D2.g₀_of i u'| + D2.ε_n i * D2.r_n i < 3 / 2 ∧ |D2.g₁_of i u'| + D2.ε_n i * D2.r_n i < 3 / 2
  hg_norm : swFinalGroupA4IsB Sel p = true → ∀ i, ∀ u' ∈ Metric.closedBall (D2.w i) (D2.r_bad i),
    ‖(WithLp.toLp 2 ![D2.g₀_of i u', D2.g₁_of i u'] : Euc 2)‖ + D2.ε_n i ≤ 1
  hBad_conv : swFinalGroupA4IsB Sel p = true → ∀ i : Fin D2.m, Convex ℝ
    {u' : Euc 2 | u' ∈ closedBall (D2.w i) (D2.r_bad i) ∧ D2.ru_of i u' = 1 ∧ D2.ww_of i u' ^ 2 + Real.sin (D2.θ_of i) ^ 2 ≤ 1}
  hus_z : swFinalGroupA4IsB Sel p = true → swFinalA0C4Z2 us ∈ Ioo (147 / 128 : ℝ) (148 / 128)
  hus_fade : swFinalGroupA4IsB Sel p = true → us ≤ (5 / 4) * swFinalA0C4DFade (swFinalA0C4Z2 us)
  hball_hy : swFinalGroupA4IsB Sel p = true → ∀ (h_y : ℝ → ℝ),
    (∀ y, h_y (-y) = -h_y y) → (∀ y ∈ Ioo (1 / 256 : ℝ) (3 / 256), h_y y ∈ Ioo (1 / 256 : ℝ) (3 / 256)) →
    (∀ y ∈ Icc (1 / 128 - rs) (1 / 128 + rs), h_y y = us + ey * (y - 1 / 128)) →
    (∀ y ∈ Ioo (1 / 256 : ℝ) (3 / 256), h_y y = us → y = 1 / 128) →
    ∀ i (u' : Euc 2), ‖u' - D2.w i‖ ≤ D2.R_out i →
      let u : Euc 2 := (kOf p)⁻¹ • (u' - p.2.1.1)
      |u 0| ≤ 9 * swFinalA0C4RhoS * (5 / 8) ∧ |u 1| ∈ Ioo (1 / 256 : ℝ) (3 / 256) ∧
      swFinalA0C4Z2 (h_y (u 1)) ∈ Ioo (147 / 128 : ℝ) (148 / 128) ∧
      |h_y (u 1)| ≤ (5 / 4) * swFinalA0C4DFade (swFinalA0C4Z2 (h_y (u 1))) ∧
      1 / 2 < |swFinalA0C4W3 (h_y (u 1))| ∧ |swFinalA0C4W3 (h_y (u 1))| ≤ swFinalA0C4Z2 (h_y (u 1))
  hcore_clear : swFinalGroupA4IsB Sel p = true → ∀ (h_y : ℝ → ℝ),
    (∀ y, h_y (-y) = -h_y y) → (∀ y ∈ Ioo (1 / 256 : ℝ) (3 / 256), h_y y ∈ Ioo (1 / 256 : ℝ) (3 / 256)) →
    (∀ y ∈ Icc (1 / 128 - rs) (1 / 128 + rs), h_y y = us + ey * (y - 1 / 128)) →
    (∀ y ∈ Ioo (1 / 256 : ℝ) (3 / 256), h_y y = us → y = 1 / 128) →
    match S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 with
    | .localFill .. => True
    | .parallelTorus l sgn α ρ _ _ _ _ _ =>
        (∀ i (u' : Euc 2), ‖u' - D2.w i‖ < D2.R_out i →
          let u : Euc 2 := (kOf p)⁻¹ • (u' - p.2.1.1)
          swFinalA0CShiftedRealWallChart Qv (D2.l_of i) (D2.θ_of i) (D2.θ₀_of i) (D2.e_of i) (D2.ε_n i)
            (D2.ru_of i) (D2.ww_of i) (D2.g₀_of i) (D2.g₁_of i) (euc2ProdToEuc4 (u', 0)) =
            (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusThickMap
              (rotAngle2D (swV3BGlue06ThetaAng (u 0 / (9 * swFinalA0C4RhoS))) torusAntiE0)
              (rotAngle2D (t_p p) torusBaseE0) (swFinalA0C4V (c_tot p) (h_y (u 1)))))) ∧
        (∀ (u : Euc 2), |u 0| < 9 * swFinalA0C4RhoS * (3 / 8) → |u 1| ∈ Ioo (1 / 256 : ℝ) (3 / 256) →
          swFinalA0C4Z2 (h_y (u 1)) ∈ Ioo (147 / 128 : ℝ) (148 / 128) →
          1 / 2 < |swFinalA0C4W3 (h_y (u 1))| → |swFinalA0C4W3 (h_y (u 1))| ≤ swFinalA0C4Z2 (h_y (u 1)) →
          (∀ i : Fin D2.m, p.2.1.1 + kOf p • u ∉ ball (D2.w i) (D2.r_bad i)) →
          (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusThickMap
            (rotAngle2D (swV3BGlue06ThetaAng (u 0 / (9 * swFinalA0C4RhoS))) torusAntiE0)
            (rotAngle2D (t_p p) torusBaseE0) (swFinalA0C4V (c_tot p) (h_y (u 1))))) ∉ v6StepDKbB Qv)

/-- Existence of `SwFinalA0B5BCrossingSpec` for every crossing `p` directly from `SwFinal_GroupA0C4`. -/
theorem swFinalGroupA0B5B1_crossingPack_exists {Sel : Extra05EPunctureSelection G}
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (c_tot t_p kOf : S2BPuncIdx Sel → ℝ)
    (hc_bd : ∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16) (hkOf_pos : ∀ p, 0 < kOf p) (p : S2BPuncIdx Sel) :
    ∃ us rs ey D2, SwFinalA0B5BCrossingSpec (Qv := Qv) (S1 := S1) (sep := sep) (G := G) Sel c_tot t_p kOf p us rs ey D2 := by
  classical
  by_cases hB : swFinalGroupA4IsB Sel p = true
  · have hpar := (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).2.2
    have hkd := hKind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2
    cases hk : S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 with
    | localFill => exfalso; dsimp only [swFinalGroupA4Tor] at hk; unfold SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus at hpar; rw [hk] at hpar; exact hpar
    | parallelTorus l sgn α ρ hα16 hρ0 hρ32 hA hB_k =>
      rw [hk] at hkd
      obtain ⟨hα0, hα200, hρ8, _, _⟩ := hkd
      obtain ⟨C⟩ := swFinalA0C4B1_exists_ctx (t_p := t_p p) l sgn hα0 hα200 hρ0 hρ8 (hc_bd p).1 (hc_bd p).2 p.2.1.1 (kOf p)
      have hG := C.hGeom_and_box hα0 hα200 hρ0 hρ8 (hc_bd p).1 (hc_bd p).2 (hkOf_pos p)
      have hR := C.hR_ord
      have hRb0 : 0 < C.R_bad_u := by linarith [hR.1, hR.2.1, hR.2.2.1, hR.2.2.2]
      have hband : C.ε_y * C.R_bad_u < min (C.u_star - 1 / 256) (3 / 256 - C.u_star) / 2 := C.hεy_band
      have hus_prop := C.hδp_prop C.u_star ⟨by linarith [C.hδp0], by linarith [C.hδp0]⟩
      refine ⟨C.u_star, C.R_bad_u, C.ε_y, C.D_two, {
        hus_lo := C.hus_band.1, hus_hi := C.hus_band.2, hrs0 := hRb0, hrs_lt := C.hRbad_lt,
        hey0 := C.hεy0, hey_le := C.hεy_le,
        hlo_in := by linarith [hband, min_le_left (C.u_star - 1 / 256) (3 / 256 - C.u_star), C.hus_band.1, C.hus_band.2],
        hhi_in := by linarith [hband, min_le_right (C.u_star - 1 / 256) (3 / 256 - C.u_star), C.hus_band.1, C.hus_band.2],
        hm := fun _ => rfl, hr_ord := fun _ => hG.1, hw_in_k := fun _ => hG.2.1, hw_disj := fun _ => hG.2.2.1,
        hw_col := fun _ => hG.2.2.2.1, hpar_bd := fun _ => hG.2.2.2.2.1, hΦ2_cd := fun _ => hG.2.2.2.2.2.1,
        hΦ2_bij := fun _ => C.hΦ2_bij hα0 hα200 hρ0 hρ8 (hc_bd p).1 (hc_bd p).2 (hkOf_pos p),
        hΦ2_inj := fun _ => C.hΦ2_inj hα0 hα200 hρ0 hρ8 (hc_bd p).1 (hc_bd p).2 (hkOf_pos p),
        hg₀_cd := fun _ _ => contDiffOn_const, hg₁_cd := fun _ => C.hg1_cd_i (hkOf_pos p),
        hbox := fun _ => hG.2.2.2.2.2.2.1, hg_norm := fun _ => hG.2.2.2.2.2.2.2,
        hBad_conv := fun _ => C.hBad_conv hα0 hα200 hρ0 hρ8 (hc_bd p).1 (hc_bd p).2 (hkOf_pos p),
        hus_z := fun _ => C.hus_z, hus_fade := fun _ => hus_prop.2.1,
        hball_hy := fun _ h_y ho _ ha _ i u' hu' => by
          dsimp only [SwFinalA0C4PatchCtx.D_two] at i hu'
          set u : Euc 2 := (kOf p)⁻¹ • (u' - p.2.1.1)
          have hbc := C.hBall_coords (hkOf_pos p) i u' hu'
          have hprop := C.hProp_i i (C.y_lin i u') ⟨hbc.2.2.2.1.le, hbc.2.2.2.2.le⟩
          have hw1_u : u 0 / (9 * swFinalA0C4RhoS) = C.w1_lin u' := by simp [u, SwFinalA0C4PatchCtx.w1_lin]
          have hu0_bd : |u 0| ≤ 9 * swFinalA0C4RhoS * (5 / 8) := by
            have hw1_38 : |C.w1_lin u'| ≤ 3 / 8 := abs_le.mpr ⟨by linarith [hbc.2.1.1, C.hlo_38], by linarith [hbc.2.1.2, C.hhi_38]⟩
            have hEq : u 0 = (9 * swFinalA0C4RhoS) * C.w1_lin u' := by rw [← hw1_u, mul_div_cancel₀ _ C.hρs0.ne']
            rw [hEq, abs_mul, abs_of_pos C.hρs0]; nlinarith [C.hρs0]
          have h1_le : |u' 1 - C.w_pt i 1| ≤ kOf p * C.R_out_u :=
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u' - C.w_pt i) 1).trans hu'
          have hdu : C.δ_u ≤ C.δ_p := min_le_left C.δ_p C.δ_n
          have hy_Ioo : C.y_lin i u' ∈ Ioo (1 / 256 : ℝ) (3 / 256) :=
            C.hδp_sub ⟨by linarith [hbc.2.2.2.1, hdu], by linarith [hbc.2.2.2.2, hdu]⟩
          have hy_pos : 0 < C.y_lin i u' := by linarith [hy_Ioo.1]
          have hi01 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
          rcases hi01 with rfl | rfl
          · have hEq : u 1 - 1 / 128 = (u' 1 - C.w_pt 0 1) / kOf p := by
              dsimp [u, SwFinalA0C4PatchCtx.w_pt, SwFinalA0C4PatchCtx.w_u]; simp; field_simp [(hkOf_pos p).ne']; ring
            have hab : |u 1 - 1 / 128| ≤ C.R_out_u := by
              rw [hEq, abs_div, abs_of_pos (hkOf_pos p), div_le_iff₀ (hkOf_pos p)]
              linarith [h1_le, mul_comm (kOf p) C.R_out_u]
            have hu1_m : u 1 ∈ Icc (1 / 128 - C.R_bad_u) (1 / 128 + C.R_bad_u) :=
              ⟨by linarith [(abs_le.mp hab).1, hR.2.2.2], by linarith [(abs_le.mp hab).2, hR.2.2.2]⟩
            have hhy_eq : h_y (u 1) = C.y_lin 0 u' := by
              rw [ha (u 1) hu1_m]; simp [SwFinalA0C4PatchCtx.y_lin, u]
            have hu1_Ioo : |u 1| ∈ Ioo (1 / 256 : ℝ) (3 / 256) := by
              rw [abs_of_pos (by linarith [hu1_m.1, C.hRbad_lt])]
              exact ⟨by linarith [hu1_m.1, C.hRbad_lt], by linarith [hu1_m.2, C.hRbad_lt]⟩
            exact ⟨hu0_bd, hu1_Ioo, by rw [hhy_eq]; exact hprop.1,
              by rw [hhy_eq, abs_of_pos hy_pos]; exact hprop.2.1,
              by rw [hhy_eq, abs_of_pos (by linarith [hprop.2.2.1])]; exact hprop.2.2.1,
              by rw [hhy_eq, abs_of_pos (by linarith [hprop.2.2.1])]; exact hprop.2.2.2.1.le⟩
          · have hEq : -(u 1) - 1 / 128 = -((u' 1 - C.w_pt 1 1) / kOf p) := by
              dsimp [u, SwFinalA0C4PatchCtx.w_pt, SwFinalA0C4PatchCtx.w_u]; simp; field_simp [(hkOf_pos p).ne']; ring
            have hab : |-(u 1) - 1 / 128| ≤ C.R_out_u := by
              rw [hEq, abs_neg, abs_div, abs_of_pos (hkOf_pos p), div_le_iff₀ (hkOf_pos p)]
              linarith [h1_le, mul_comm (kOf p) C.R_out_u]
            have hu1_m : -(u 1) ∈ Icc (1 / 128 - C.R_bad_u) (1 / 128 + C.R_bad_u) :=
              ⟨by linarith [(abs_le.mp hab).1, hR.2.2.2], by linarith [(abs_le.mp hab).2, hR.2.2.2]⟩
            have hhy_eq : h_y (u 1) = -C.y_lin 1 u' := by
              have hneg : -h_y (u 1) = C.y_lin 1 u' := by
                rw [← ho (u 1), ha (-(u 1)) hu1_m]; simp [SwFinalA0C4PatchCtx.y_lin, u]
              linarith
            have hu1_Ioo : |u 1| ∈ Ioo (1 / 256 : ℝ) (3 / 256) := by
              rw [abs_of_neg (by linarith [hu1_m.1, C.hRbad_lt])]
              exact ⟨by linarith [hu1_m.1, C.hRbad_lt], by linarith [hu1_m.2, C.hRbad_lt]⟩
            exact ⟨hu0_bd, hu1_Ioo, by rw [hhy_eq, swFinalA0C4Z2_neg]; exact hprop.1,
              by rw [hhy_eq, abs_neg, abs_of_pos hy_pos, swFinalA0C4Z2_neg]; exact hprop.2.1,
              by rw [hhy_eq, swFinalA0C4W3_neg, abs_neg, abs_of_pos (by linarith [hprop.2.2.1])]; exact hprop.2.2.1,
              by rw [hhy_eq, swFinalA0C4W3_neg, abs_neg, abs_of_pos (by linarith [hprop.2.2.1]), swFinalA0C4Z2_neg]; exact hprop.2.2.2.1.le⟩,
        hcore_clear := fun _ h_y ho hm ha hu => by
          rw [hk]
          have hCC := swFinalA0C4_core_and_clear hLift hCorner_pw hα0 hα200 hρ0 hρ8 (hc_bd p).1 (hc_bd p).2 (hkOf_pos p) C h_y ho hm ha hu
          exact ⟨fun i u' hu' => (hCC.1 i u' hu').2.2, hCC.2⟩ }⟩
  · let D0 : SwFinalA0CWallPatchData Qv.Q.S.κ :=
      { m := 0, w := Fin.elim0, r_bad := Fin.elim0, R_mid := Fin.elim0, R_out := Fin.elim0, R_bad := Fin.elim0,
        l_of := Fin.elim0, θ_of := Fin.elim0, θ₀_of := Fin.elim0, e_of := Fin.elim0, ε_n := Fin.elim0, r_n := Fin.elim0,
        ru_of := Fin.elim0, ww_of := Fin.elim0, g₀_of := Fin.elim0, g₁_of := Fin.elim0 }
    exact ⟨1 / 128, 1 / 2048, 1 / 2, D0, {
      hus_lo := by norm_num, hus_hi := by norm_num, hrs0 := by norm_num, hrs_lt := by norm_num,
      hey0 := by norm_num, hey_le := by norm_num, hlo_in := by norm_num, hhi_in := by norm_num,
      hm := fun h => absurd h hB, hr_ord := fun h => absurd h hB, hw_in_k := fun h => absurd h hB,
      hw_disj := fun h => absurd h hB, hw_col := fun h => absurd h hB, hpar_bd := fun h => absurd h hB,
      hΦ2_cd := fun h => absurd h hB, hΦ2_bij := fun h => absurd h hB, hΦ2_inj := fun h => absurd h hB,
      hg₀_cd := fun h => absurd h hB, hg₁_cd := fun h => absurd h hB, hbox := fun h => absurd h hB,
      hg_norm := fun h => absurd h hB, hBad_conv := fun h => absurd h hB, hus_z := fun h => absurd h hB,
      hus_fade := fun h => absurd h hB, hball_hy := fun h => absurd h hB, hcore_clear := fun h => absurd h hB }⟩

/-- Bundled Stage-2 pushed cap hypotheses consumed by `swFinalGroupA0B5B_select_allCrossing_wallParams_and_patchData`. -/
structure SwFinalA0B5BStage2Hyp (Sel : Extra05EPunctureSelection G)
    (k_exp : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ)
    (c_tot t_p lam u₁_star R_s ε_y : S2BPuncIdx Sel → ℝ)
    (D_cap : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (h_y : S2BPuncIdx Sel → ℝ → ℝ) (Φ_push : S2BPuncIdx Sel → SmoothDiffeo4D M)
    (Φ_sub Φ_ch : S2BPuncIdx Sel → Euc4 → M) : Prop where
  hΦch_inj : ∀ p, Set.InjOn (Φ_ch p) swFinalGroupA4Usub
  hΦch_eq : ∀ p, ∀ w ∈ swFinalGroupA4Usub, (‖euc4SndCLM w‖ ≤ 1 ∨ 3 / 8 ≤ |w 1| ∨ 1 / 32 ≤ |w 3|) → Φ_ch p w = Φ_sub p w
  hΦch_4reg : ∀ p, ∀ w ∈ swFinalGroupA4Usub, 1 < ‖euc4SndCLM w‖ →
    (3 / 8 ≤ |w 1| ∨ w 2 ≤ 0 ∨ |w 3| ≤ 1 / 2 ∨ |w 2| < |w 3|) → Φ_ch p w ∉ v6StepDKbB Qv
  hΦsub_A : ∀ p, swFinalGroupA4IsB Sel p = false → Disjoint (Φ_sub p '' swFinalGroupA4Usub) (v6StepDKbB Qv)
  hΦsub_B : ∀ p (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 → swFinalGroupA4IsB Sel p = true →
    Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
      (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
        (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
        (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
        ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u))
  hPar_eq : ∀ p, swFinalGroupA4IsB Sel p = true →
    match S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 with
    | .localFill .. => True
    | .parallelTorus l sgn α ρ _ _ _ _ _ =>
        ∀ (θ φ : BoundaryS1) (v : Euc 2),
          (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
          ‖v‖ ≤ 1 + c_tot p →
          (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap θ.1 φ.1 v) =
            (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v))
  hDcap_out : ∀ x (u' : ClosedD2), ‖u'.1‖ < 1 →
    (∀ i : Fin (swFinalGroupF_n Sel x), k_exp x i * (3 / 80 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖) →
    (D_cap x).disc.core u' ∉ v6StepDKbB Qv
  hDcap_germ : ∀ x (i : Fin (swFinalGroupF_n Sel x)) (u_loc : Euc 2), ‖u_loc‖ < 3 / 80 →
    let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
    (D_cap x).disc.extMap (euc2ProdToEuc4 ((swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_loc, 0)) =
      Φ_push p (Φ_ch p (WithLp.toLp 2 ![0, swFinalGroupA4CenterZ1 Sel p + u_loc 0, 5 / 4, u_loc 1]))
  hPush : ∀ p,
    let c₁ := swFinalGroupA4CenterZ1 Sel p
    let ρ_s : ℝ := 1 / 4096
    let cP : Euc 2 := WithLp.toLp 2 ![(9 / 2) * ρ_s, 0]
    let cM : Euc 2 := WithLp.toLp 2 ![-(9 / 2) * ρ_s, 0]
    (∀ y, h_y p (-y) = -h_y p y) ∧
    (∀ y ∈ Icc (1 / 128 - R_s p) (1 / 128 + R_s p), h_y p y = u₁_star p + ε_y p * (y - 1 / 128)) ∧
    (∀ y ∈ Ioo (1 / 256) (3 / 256), h_y p y ∈ Ioo (1 / 256) (3 / 256)) ∧
    (∀ (s₁ z₂ : ℝ) (u_loc : Euc 2), 19 / 16 ≤ z₂ → 1 / 64 ≤ ‖u_loc‖ →
      WithLp.toLp 2 ![s₁, c₁ + u_loc 0, z₂, u_loc 1] ∈ swFinalGroupA4Usub →
      Φ_push p (Φ_ch p (WithLp.toLp 2 ![s₁, c₁ + u_loc 0, z₂, u_loc 1])) =
        Φ_ch p (WithLp.toLp 2 ![s₁, c₁ + u_loc 0, z₂, u_loc 1])) ∧
    (∀ (s₁ : ℝ) (u_loc : Euc 2), |s₁| ≤ 1 / 16 → ‖u_loc‖ ≤ 1 / 64 →
      (17 / 16) * ρ_s ≤ ‖u_loc - cP‖ → (17 / 16) * ρ_s ≤ ‖u_loc - cM‖ →
      ∃ w ∈ swFinalGroupA4Usub, Φ_push p (Φ_ch p (WithLp.toLp 2 ![s₁, c₁ + u_loc 0, 5 / 4, u_loc 1])) = Φ_ch p w ∧
        (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ ∧
        ((3 / 8 ≤ |w 1| ∨ w 2 ≤ 0 ∨ |w 3| ≤ 1 / 2 ∨ |w 2| < |w 3|) ∨
          (|u_loc 0| < 9 * ρ_s * (3 / 8) ∧ |u_loc 1| ∈ Ioo (1 / 256) (3 / 256) ∧
            swA0B4Z2Drop (h_y p (u_loc 1)) ∈ Ioo (147 / 128) (148 / 128) ∧
            w = WithLp.toLp 2 ![s₁, u_loc 0 / (9 * ρ_s), swA0B4Z2Drop (h_y p (u_loc 1)),
              h_y p (u_loc 1) / swA0B4DFade (swA0B4Z2Drop (h_y p (u_loc 1)))] ∧
            1 / 2 < |w 3| ∧ |w 3| ≤ w 2))) ∧
    (∀ (s₁ : ℝ) (u_loc : Euc 2), |s₁| ≤ 1 / 16 → |u_loc 0| ≤ 9 * ρ_s * (5 / 8) →
      |u_loc 1| ∈ Ioo (1 / 256) (3 / 256) →
      swA0B4Z2Drop (h_y p (u_loc 1)) ∈ Icc (147 / 128) (149 / 128) →
      |h_y p (u_loc 1)| ≤ (5 / 4) * swA0B4DFade (swA0B4Z2Drop (h_y p (u_loc 1))) →
      Φ_push p (Φ_ch p (WithLp.toLp 2 ![s₁, c₁ + u_loc 0, 5 / 4, u_loc 1])) =
        Φ_ch p (WithLp.toLp 2 ![s₁, u_loc 0 / (9 * ρ_s), swA0B4Z2Drop (h_y p (u_loc 1)),
          h_y p (u_loc 1) / swA0B4DFade (swA0B4Z2Drop (h_y p (u_loc 1)))]))

end BPartnerCrossingPack

#print axioms Poincare4DModern.Core.swFinalGroupA0B5B1_crossingPack_exists

end Poincare4DModern.Core
