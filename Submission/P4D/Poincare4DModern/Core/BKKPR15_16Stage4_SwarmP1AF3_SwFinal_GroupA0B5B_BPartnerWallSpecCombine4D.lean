/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B5B0_TauReflHelper4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Group A0B5B: Multi-Crossing B-Partner Wall-Patch Combiner & `SwFinalA0CWallPatchSpec` Closer (`τ_u`-Aware) -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section BPartnerWallSpecCombine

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

/-- **Master Multi-Crossing B-Partner Wall-Patch Parameter Selector & `SwFinalA0CWallPatchSpec` Combiner (`τ_u`-Aware)**. -/
theorem swFinalGroupA0B5B_select_allCrossing_wallParams_and_patchData
    {Sel : Extra05EPunctureSelection G}
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (R_src : SwFinalGroupFPosIdx Sel → ℝ)
    (a : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ)
    (hR_lt1 : ∀ x, R_src x < 1) (ha0 : ∀ x i, 0 < a x i)
    (ha_R : ∀ x i, ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a x i < R_src x)
    (ha_sep : ∀ x, Pairwise fun i j : Fin (swFinalGroupF_n Sel x) =>
      Disjoint (Metric.ball (swFinalGroupF_puncEquiv Sel x i).1.1 (2 * a x i))
        (Metric.ball (swFinalGroupF_puncEquiv Sel x j).1.1 (2 * a x j)))
    (k_exp : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ)
    (hk_bd : ∀ x i, 0 < k_exp x i ∧ k_exp x i ≤ 1 ∧ k_exp x i * (3 / 80 : ℝ) < a x i / 2)
    (τ_u : S2BPuncIdx Sel → Bool)
    (c_tot t_p lam : S2BPuncIdx Sel → ℝ)
    (hc_bd : ∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16)
    (htp_B : ∀ p, swFinalGroupA4IsB Sel p = true → -(5 / 4 : ℝ) ≤ t_p p ∧ t_p p ≤ -(3 / 4)) :
    ∃ (u₁_star R_s ε_y : S2BPuncIdx Sel → ℝ)
      (D_wall : SwFinalGroupFPosIdx Sel → SwFinalA0CWallPatchData Qv.Q.S.κ),
      (∀ p, 1 / 256 < u₁_star p ∧ u₁_star p < 3 / 256 ∧ 0 < R_s p ∧ R_s p < 1 / 256 ∧
        0 < ε_y p ∧ ε_y p ≤ 1 ∧ 1 / 256 < u₁_star p - ε_y p * R_s p ∧ u₁_star p + ε_y p * R_s p < 3 / 256) ∧
      (∀ x (k : Fin (D_wall x).m), 0 < (D_wall x).r_bad k ∧ (D_wall x).r_bad k < (D_wall x).R_mid k ∧
        (D_wall x).R_mid k < (D_wall x).R_out k ∧ (D_wall x).R_out k < (D_wall x).R_bad k) ∧
      (∀ (D_cap : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
         (h_y : S2BPuncIdx Sel → ℝ → ℝ) (Φ_push : S2BPuncIdx Sel → SmoothDiffeo4D M)
         (Φ_sub Φ_ch : S2BPuncIdx Sel → Euc4 → M),
         SwFinalA0B5BStage2HypTau (Qv := Qv) (S1 := S1) (sep := sep) (G := G) Sel k_exp τ_u c_tot t_p lam
           u₁_star R_s ε_y D_cap h_y Φ_push Φ_sub Φ_ch →
         (∀ x (k : Fin (D_wall x).m) (u' : ClosedD2), u'.1 ∈ closedBall ((D_wall x).w k) ((D_wall x).R_out k) →
           ‖u'.1‖ < R_src x ∧
           (∀ j : Fin (swFinalGroupF_g Sel x), swFinalGroupA3_germRadius Sel k_exp x j ≤ ‖u'.1 - swFinalGroupA3_germCenter Sel k_exp x j‖) ∧
           ∃ p w, w ∈ swFinalGroupA4Usub ∧ (147 / 128 : ℝ) < w 2 ∧ 1 / 2 < |w 3| ∧ (D_cap x).disc.core u' = Φ_sub p w) ∧
         (∀ x (u' : ClosedD2), ‖u'.1‖ < 1 →
           (∀ j : Fin (swFinalGroupF_g Sel x), swFinalGroupA3_germRadius Sel k_exp x j ≤ ‖u'.1 - swFinalGroupA3_germCenter Sel k_exp x j‖) →
           (∀ k : Fin (D_wall x).m, u'.1 ∉ Metric.ball ((D_wall x).w k) ((D_wall x).r_bad k)) →
           (D_cap x).disc.core u' ∉ v6StepDKbB Qv) ∧
         (∀ (C_shr : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)),
           (∀ x (k : Fin (D_wall x).m) (u' : ClosedD2), u'.1 ∈ closedBall ((D_wall x).w k) ((D_wall x).R_out k) →
             (C_shr x).disc.core u' = (D_cap x).disc.core u') →
           (∀ x (u' : Euc 2), ‖u'‖ < 1 →
             (∀ j : Fin (swFinalGroupF_g Sel x), swFinalGroupA3_germRadius Sel k_exp x j ≤ ‖u' - swFinalGroupA3_germCenter Sel k_exp x j‖) →
             (∀ k : Fin (D_wall x).m, (D_wall x).R_mid k ≤ ‖u' - (D_wall x).w k‖) →
             ∀ v : ClosedD2, (C_shr x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) →
           ∀ x, SwFinalA0CWallPatchSpec (C_shr x) (R_src x) (swFinalGroupA3_germCenter Sel k_exp x)
             (swFinalGroupA3_germRadius Sel k_exp x) (swFinalGroupA3_eps Sel x) (D_wall x))) := by
  classical
  let xOf (p : S2BPuncIdx Sel) : SwFinalGroupFPosIdx Sel := swFinalGroupF_owner Sel (true, p)
  let iOf (p : S2BPuncIdx Sel) : Fin (swFinalGroupF_n Sel (xOf p)) := (swFinalGroupF_puncEquiv Sel (xOf p)).symm p.2
  let kOf (p : S2BPuncIdx Sel) : ℝ := k_exp (xOf p) (iOf p)
  let pPt (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) : Euc 2 := (swFinalGroupF_puncEquiv Sel x i).1.1
  have hkOf_eq (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) :
      kOf ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ = k_exp x i := by
    change k_exp x ((swFinalGroupF_puncEquiv Sel x).symm (swFinalGroupF_puncEquiv Sel x i)) = k_exp x i
    rw [Equiv.symm_apply_apply]
  choose us rs ey D2 pk using fun p =>
    swFinalGroupA0B5B1_crossingPack_exists (hLift := hLift) (Sel := Sel) hCorner_pw hKind c_tot t_p kOf hc_bd
      (fun q => (hk_bd (xOf q) (iOf q)).1) p
  let Dr (p : S2BPuncIdx Sel) : SwFinalA0CWallPatchData Qv.Q.S.κ := swA0B5BReflectPatchData (τ_u p) p.2.1.1 (D2 p)
  have hGeom (p : S2BPuncIdx Sel) (hB : swFinalGroupA4IsB Sel p = true) := swFinalGroupA0B5B0_reflect_geom (pk p) (τ_u p) hB
  let ι_B (x : SwFinalGroupFPosIdx Sel) :=
    {i : Fin (swFinalGroupF_n Sel x) // swFinalGroupA4IsB Sel ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ = true}
  let pB (x : SwFinalGroupFPosIdx Sel) (b : ι_B x) : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x b.1⟩
  let eB (x : SwFinalGroupFPosIdx Sel) : (Σ b : ι_B x, Fin (Dr (pB x b)).m) ≃ Fin (Fintype.card (Σ b : ι_B x, Fin (Dr (pB x b)).m)) :=
    Fintype.equivFin _
  let D_wall (x : SwFinalGroupFPosIdx Sel) : SwFinalA0CWallPatchData Qv.Q.S.κ :=
    swFinalA0C4_sigma_patchData (fun b : ι_B x => Dr (pB x b)) (eB x)
  have hRefl_loc (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) (u' : Euc 2) :
      let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
      let u_loc : Euc 2 := swA0B5BRefl2CLM (τ_u p) ((k_exp x i)⁻¹ • (u' - p.2.1.1))
      swA0B5BAffRefl (τ_u p) p.2.1.1 u' = p.2.1.1 + k_exp x i • u_loc ∧
      (kOf p)⁻¹ • (swA0B5BAffRefl (τ_u p) p.2.1.1 u' - p.2.1.1) = u_loc := by
    intro p u_loc; have hk0 := (hk_bd x i).1
    have h1 : swA0B5BAffRefl (τ_u p) p.2.1.1 u' = p.2.1.1 + k_exp x i • u_loc := by
      dsimp only [swA0B5BAffRefl, u_loc]; rw [map_smul, smul_smul, mul_inv_cancel₀ hk0.ne', one_smul]
    exact ⟨h1, by rw [h1, hkOf_eq, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hk0.ne', one_smul]⟩
  have hAff_dist (p : S2BPuncIdx Sel) (r : Fin (D2 p).m) (u' : Euc 2) :
      ‖swA0B5BAffRefl (τ_u p) p.2.1.1 u' - (D2 p).w r‖ = ‖u' - (Dr p).w r‖ := by
    have h := swA0B5BAffRefl_sub_norm (τ_u p) p.2.1.1 u' ((Dr p).w r)
    rwa [show swA0B5BAffRefl (τ_u p) p.2.1.1 ((Dr p).w r) = (D2 p).w r from swA0B5BAffRefl_invol (τ_u p) p.2.1.1 ((D2 p).w r)] at h
  have hWall_ord (x : SwFinalGroupFPosIdx Sel) (k : Fin (D_wall x).m) :
      0 < (D_wall x).r_bad k ∧ (D_wall x).r_bad k < (D_wall x).R_mid k ∧
      (D_wall x).R_mid k < (D_wall x).R_out k ∧ (D_wall x).R_out k < (D_wall x).R_bad k :=
    (hGeom (pB x ((eB x).symm k).1) ((eB x).symm k).1.2).1 ((eB x).symm k).2
  refine ⟨us, rs, ey, D_wall,
    fun p => ⟨(pk p).hus_lo, (pk p).hus_hi, (pk p).hrs0, (pk p).hrs_lt.trans (by norm_num),
      (pk p).hey0, (pk p).hey_le.trans (by norm_num), (pk p).hlo_in, (pk p).hhi_in⟩, hWall_ord, ?_⟩
  rintro D_cap h_y Φ_push Φ_sub Φ_ch ⟨hΦch_inj, hΦch_eq, hΦch_4reg, hΦsub_A, hΦsub_B, hPar_eq, hDcap_out, hDcap_germ, hPush⟩
  have hhy_uniq (p : S2BPuncIdx Sel) (hB : swFinalGroupA4IsB Sel p = true) :
      ∀ y ∈ Ioo (1 / 256 : ℝ) (3 / 256), h_y p y = us p → y = 1 / 128 := by
    have hc1 : |swFinalGroupA4CenterZ1 Sel p| ≤ 3 / 8 := by unfold swFinalGroupA4CenterZ1; split_ifs; norm_num
    exact swFinalA0C4_hy_uniq_of_push hc1 ⟨(pk p).hus_lo, (pk p).hus_hi⟩ ((pk p).hus_z hB)
      ((pk p).hus_fade hB) (pk p).hrs0 (hΦch_inj p) (hPush p).2.1 (hPush p).2.2.2.2.2
  have hCore_germ (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2)
      (hraw_lt : ‖(k_exp x i)⁻¹ • (u'.1 - pPt x i)‖ < 3 / 80) :
      let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
      let u_loc : Euc 2 := swA0B5BRefl2CLM (τ_u p) ((k_exp x i)⁻¹ • (u'.1 - pPt x i))
      (D_cap x).disc.core u' = Φ_push p (Φ_ch p (WithLp.toLp 2 ![0, swFinalGroupA4CenterZ1 Sel p + u_loc 0, 5 / 4, u_loc 1])) := by
    intro p u_loc; let u_raw := (k_exp x i)⁻¹ • (u'.1 - pPt x i)
    have hrep : u'.1 = pPt x i + k_exp x i • u_raw := by dsimp only [u_raw]; rw [smul_inv_smul₀ (hk_bd x i).1.ne', add_sub_cancel]
    have h0 := hDcap_germ x i u_raw hraw_lt; rw [← hrep] at h0
    change (D_cap x).disc.framing (u', ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [← (D_cap x).disc.extMap_eq]; change (D_cap x).disc.extMap (euc2ProdToEuc4 (u'.1, 0)) = _; rw [h0]
    refine congrArg (Φ_push p) (congrArg (Φ_ch p) ?_)
    ext t; fin_cases t <;> simp [u_loc, u_raw, p, pPt, swA0B5BRefl2CLM_apply0, swA0B5BRefl2CLM_apply1] <;> (cases τ_u p <;> simp <;> ring)
  have hPatch_gt (x : SwFinalGroupFPosIdx Sel) (k : Fin (D_wall x).m) (u' : ClosedD2)
      (hu' : u'.1 ∈ closedBall ((D_wall x).w k) ((D_wall x).R_out k)) :
      let bk := (eB x).symm k; let p := pB x bk.1
      let u_loc : Euc 2 := swA0B5BRefl2CLM (τ_u p) ((k_exp x bk.1.1)⁻¹ • (u'.1 - p.2.1.1))
      let w : Euc4 := WithLp.toLp 2 ![0, u_loc 0 / (9 * swFinalA0C4RhoS),
        swFinalA0C4Z2 (h_y p (u_loc 1)), swFinalA0C4W3 (h_y p (u_loc 1))]
      w ∈ swFinalGroupA4Usub ∧ (147 / 128 : ℝ) < w 2 ∧ (D_cap x).disc.core u' = Φ_sub p w ∧
      1 / 2 < |w 3| ∧ |swFinalA0C4W3 (h_y p (u_loc 1))| ≤ swFinalA0C4Z2 (h_y p (u_loc 1)) ∧
      swFinalA0C4Z2 (h_y p (u_loc 1)) ∈ Ioo (147 / 128 : ℝ) (148 / 128) := by
    intro bk p u_loc w
    let Tu' : Euc 2 := swA0B5BAffRefl (τ_u p) p.2.1.1 u'.1
    have hle : ‖Tu' - (D2 p).w bk.2‖ ≤ (D2 p).R_out bk.2 := by
      rw [hAff_dist p bk.2 u'.1]; exact (by simpa [mem_closedBall, dist_eq_norm] using hu' : ‖u'.1 - (D_wall x).w k‖ ≤ (D_wall x).R_out k)
    have hB1 := (pk p).hball_hy bk.1.2 (h_y p) (hPush p).1 (hPush p).2.2.1 (hPush p).2.1 (hhy_uniq p bk.1.2) bk.2 Tu' hle
    rw [(hRefl_loc x bk.1.1 u'.1).2] at hB1
    have hu_norm : ‖u_loc‖ < 3 / 80 := by
      have hsq : ‖u_loc‖ ^ 2 = (u_loc 0) ^ 2 + (u_loc 1) ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have h0 : (u_loc 0) ^ 2 ≤ (9 * swFinalA0C4RhoS * (5 / 8)) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (u_loc 0), hB1.1]
      have h1 : (u_loc 1) ^ 2 < (3 / 256 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (u_loc 1), hB1.2.1.2]
      unfold swFinalA0C4RhoS at h0; nlinarith [norm_nonneg u_loc]
    have hcore := hCore_germ x bk.1.1 u' (by rwa [← swA0B5BRefl2CLM_norm (τ_u p)])
    have hbox := (hPush p).2.2.2.2.2 0 u_loc (by norm_num) hB1.1 hB1.2.1
      ⟨(hB1.2.2.1.1 : (147 / 128 : ℝ) < swA0B4Z2Drop (h_y p (u_loc 1))).le, by
        have hlt : swA0B4Z2Drop (h_y p (u_loc 1)) < 148 / 128 := hB1.2.2.1.2; linarith⟩ hB1.2.2.2.1
    have hwU : w ∈ swFinalGroupA4Usub := by
      refine ⟨by simp [w], ?_, ?_⟩
      · change |u_loc 0 / (9 * swFinalA0C4RhoS)| < 11 / 16
        have hρ0 : (0 : ℝ) < 9 * swFinalA0C4RhoS := by unfold swFinalA0C4RhoS; norm_num
        rw [abs_div, abs_of_pos hρ0, div_lt_iff₀ hρ0]; nlinarith [hB1.1, hρ0]
      · have hsq : ‖euc4SndCLM w‖ ^ 2 = (w 2) ^ 2 + (w 3) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
        have hw2_gt : 147 / 128 < w 2 := hB1.2.2.1.1; have hw2_lt : w 2 < 148 / 128 := hB1.2.2.1.2
        have hw3_le : |w 3| ≤ w 2 := hB1.2.2.2.2.2
        have hw3_sq : (w 3) ^ 2 ≤ (w 2) ^ 2 := by rw [← sq_abs (w 3)]; nlinarith [abs_nonneg (w 3)]
        nlinarith [norm_nonneg (euc4SndCLM w)]
    have hEq_ch : Φ_ch p w = Φ_sub p w := hΦch_eq p w hwU (Or.inr (Or.inr (by change 1 / 32 ≤ |swFinalA0C4W3 (h_y p (u_loc 1))|; linarith [hB1.2.2.2.2.1])))
    refine ⟨hwU, hB1.2.2.1.1, ?_, hB1.2.2.2.2.1, hB1.2.2.2.2.2, hB1.2.2.1⟩
    rw [hcore, hbox, ← hEq_ch]; rfl
  let uC := swFinalGroupA3_germCenter Sel k_exp
  let δR := swFinalGroupA3_germRadius Sel k_exp
  let εP := swFinalGroupA3_eps Sel
  let flO := swFinalGroupA3_flankOffset
  have hCore_clear (x : SwFinalGroupFPosIdx Sel) (u' : ClosedD2) (hu'1 : ‖u'.1‖ < 1)
      (hPunc : ∀ j : Fin (swFinalGroupF_g Sel x), δR x j ≤ ‖u'.1 - uC x j‖)
      (hOutW : ∀ k : Fin (D_wall x).m, u'.1 ∉ Metric.ball ((D_wall x).w k) ((D_wall x).r_bad k)) :
      (D_cap x).disc.core u' ∉ v6StepDKbB Qv := by
    by_cases hNear : ∃ i : Fin (swFinalGroupF_n Sel x), ‖u'.1 - pPt x i‖ < k_exp x i * (3 / 80 : ℝ)
    · rcases hNear with ⟨i, hi⟩
      let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
      let u_raw : Euc 2 := (k_exp x i)⁻¹ • (u'.1 - pPt x i)
      let u_loc : Euc 2 := swA0B5BRefl2CLM (τ_u p) u_raw
      have hk0 : 0 < k_exp x i := (hk_bd x i).1
      have hraw_lt : ‖u_raw‖ < 3 / 80 := by
        dsimp only [u_raw]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk0.le), inv_mul_lt_iff₀ hk0]; simpa [mul_comm] using hi
      have hu_lt : ‖u_loc‖ < 3 / 80 := by simpa only [u_loc, swA0B5BRefl2CLM_norm] using hraw_lt
      rw [hCore_germ x i u' hraw_lt]
      by_cases h64 : 1 / 64 ≤ ‖u_loc‖
      · let z0 : Euc4 := WithLp.toLp 2 ![0, swFinalGroupA4CenterZ1 Sel p + u_loc 0, 5 / 4, u_loc 1]
        have hc1 : |swFinalGroupA4CenterZ1 Sel p| ≤ 3 / 8 := by unfold swFinalGroupA4CenterZ1; split_ifs <;> norm_num
        have hsq : ‖euc4SndCLM z0‖ ^ 2 = (5 / 4 : ℝ) ^ 2 + (u_loc 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [z0, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
        have h0 : |u_loc 0| < 3 / 80 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u_loc 0).trans_lt hu_lt
        have h1 : |u_loc 1| < 3 / 80 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u_loc 1).trans_lt hu_lt
        have hzU : z0 ∈ swFinalGroupA4Usub := by
          have h1s : (u_loc 1) ^ 2 < (3 / 80 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (u_loc 1)]
          exact ⟨by simp [z0], (abs_add_le _ _).trans_lt (by linarith), by nlinarith [norm_nonneg (euc4SndCLM z0)]⟩
        rw [(hPush p).2.2.2.1 0 (5 / 4) u_loc (by norm_num) h64 hzU]
        exact hΦch_4reg p z0 hzU (by nlinarith [norm_nonneg (euc4SndCLM z0), sq_nonneg (u_loc 1)]) (Or.inr (Or.inr (Or.inl (by change |u_loc 1| ≤ 1 / 2; linarith))))
      · push Not at h64
        have hgeFl (b : Bool) : (17 / 16 : ℝ) * (1 / 4096) ≤ ‖u_loc - flO b‖ := by
          let b' : Bool := xor b (τ_u p)
          let j : Fin (swFinalGroupF_g Sel x) := if b' then ⟨i.1, by dsimp [swFinalGroupF_g]; omega⟩
            else ⟨i.1 + swFinalGroupF_n Sel x, by dsimp [swFinalGroupF_g]; omega⟩
          have hpj : swFinalGroupF_parent Sel x j = i := by
            cases hb' : b'
            · dsimp [j, swFinalGroupF_parent]; rw [hb']; simp only [Bool.false_eq_true, ↓reduceIte]; simp [show ¬(i.1 + swFinalGroupF_n Sel x < swFinalGroupF_n Sel x) by omega]
            · dsimp [j, swFinalGroupF_parent]; rw [hb']; simp [i.2]
          have hbj : swFinalGroupF_isPos Sel x j = b' := by
            cases hb' : b'
            · dsimp [j, swFinalGroupF_isPos]; rw [hb']; simp only [Bool.false_eq_true, ↓reduceIte]; simp [show ¬(i.1 + swFinalGroupF_n Sel x < swFinalGroupF_n Sel x) by omega]
            · dsimp [j, swFinalGroupF_isPos]; rw [hb']; simp [i.2]
          have hfl : swA0B5BRefl2CLM (τ_u p) (flO b') = flO b := by
            ext t; fin_cases t
            · change swA0B5BRefl2CLM (τ_u p) (flO b') 0 = flO b 0
              rw [swA0B5BRefl2CLM_apply0]; cases hτ : τ_u p <;> cases b <;> simp [b', hτ, flO, swFinalGroupA3_flankOffset]
            · change swA0B5BRefl2CLM (τ_u p) (flO b') 1 = flO b 1
              rw [swA0B5BRefl2CLM_apply1]; cases b <;> cases b' <;> simp [flO, swFinalGroupA3_flankOffset]
          rw [← hfl, show u_loc - swA0B5BRefl2CLM (τ_u p) (flO b') =
            swA0B5BRefl2CLM (τ_u p) (u_raw - flO b') by rw [map_sub], swA0B5BRefl2CLM_norm]
          have hp := hPunc j; dsimp only [δR, uC, swFinalGroupA3_germRadius, swFinalGroupA3_germCenter] at hp; rw [hpj, hbj] at hp
          have hsub : u'.1 - (pPt x i + k_exp x i • flO b') = k_exp x i • (u_raw - flO b') := by
            dsimp only [u_raw]; rw [smul_sub, smul_inv_smul₀ hk0.ne']; abel
          rw [show (swFinalGroupF_puncEquiv Sel x i).1.1 = pPt x i from rfl, hsub, norm_smul, Real.norm_of_nonneg hk0.le] at hp
          exact (mul_le_mul_iff_of_pos_left hk0).mp hp
        obtain ⟨w, hwU, hwEq, hsnd17, hCase⟩ := (hPush p).2.2.2.2.1 0 u_loc (by norm_num) h64.le
          (by simpa [flO, swFinalGroupA3_flankOffset] using hgeFl true) (by simpa [flO, swFinalGroupA3_flankOffset] using hgeFl false)
        rw [hwEq]
        rcases hCase with h4 | ⟨hu0_lt, hu1_Ioo, hz2_Ioo, hw_eq, hw3_lo, hw3_hi⟩
        · exact hΦch_4reg p w hwU (by linarith) h4
        · rw [hΦch_eq p w hwU (Or.inr (Or.inr (by linarith)))]
          by_cases hB : swFinalGroupA4IsB Sel p = true
          · have hpar := (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).2.2
            have hPE := hPar_eq p hB
            have hCC := (pk p).hcore_clear hB (h_y p) (hPush p).1 (hPush p).2.2.1 (hPush p).2.1 (hhy_uniq p hB)
            cases hk : S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 with
            | localFill => exfalso; dsimp only [swFinalGroupA4Tor] at hk; unfold SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus at hpar; rw [hk] at hpar; exact hpar
            | parallelTorus l sgn α ρ hα16 hρ0 hρ32 hA hB_k =>
              rw [hk] at hPE hCC; rw [hw_eq] at hw3_lo hw3_hi ⊢
              change 1 / 2 < |swFinalA0C4W3 (h_y p (u_loc 1))| at hw3_lo
              change |swFinalA0C4W3 (h_y p (u_loc 1))| ≤ swFinalA0C4Z2 (h_y p (u_loc 1)) at hw3_hi
              have heval := swA0B5B_bPartner_eval_eq (fun s₁ s₂ r_v u hr hu => hΦsub_B p s₁ s₂ r_v u hr hu hB)
                hPE (hc_bd p).1 (htp_B p hB).1 (htp_B p hB).2 (u_loc 0 / (9 * swFinalA0C4RhoS)) (h_y p (u_loc 1)) hz2_Ioo hw3_hi
              rw [show WithLp.toLp 2 ![(0 : ℝ), u_loc 0 / (9 * (1 / 4096)), swA0B4Z2Drop (h_y p (u_loc 1)),
                h_y p (u_loc 1) / swA0B4DFade (swA0B4Z2Drop (h_y p (u_loc 1)))] =
                WithLp.toLp 2 ![0, u_loc 0 / (9 * swFinalA0C4RhoS), swFinalA0C4Z2 (h_y p (u_loc 1)), swFinalA0C4W3 (h_y p (u_loc 1))] from rfl, heval]
              refine hCC.2 u_loc hu0_lt hu1_Ioo hz2_Ioo hw3_lo hw3_hi fun r => ?_
              have hout := hOutW (eB x ⟨⟨i, hB⟩, r⟩)
              dsimp only [D_wall, swFinalA0C4_sigma_patchData] at hout; rw [Equiv.symm_apply_apply] at hout
              rw [hkOf_eq, ← (hRefl_loc x i u'.1).1, Metric.mem_ball, dist_eq_norm, hAff_dist p r u'.1]
              rw [Metric.mem_ball, dist_eq_norm] at hout; exact hout
          · exact Set.disjoint_left.mp (hΦsub_A p (Bool.eq_false_iff.mpr hB)) ⟨w, hwU, rfl⟩
    · push Not at hNear; exact hDcap_out x u' hu'1 hNear
  let pK (x : SwFinalGroupFPosIdx Sel) (k : Fin (D_wall x).m) := pB x ((eB x).symm k).1
  let bK (x : SwFinalGroupFPosIdx Sel) (k : Fin (D_wall x).m) := ((eB x).symm k).1.2
  let rK (x : SwFinalGroupFPosIdx Sel) (k : Fin (D_wall x).m) := ((eB x).symm k).2
  have hD_rb (x : SwFinalGroupFPosIdx Sel) (k : Fin (D_wall x).m) : ‖(D_wall x).w k - pPt x ((eB x).symm k).1.1‖ + (D_wall x).R_bad k < k_exp x ((eB x).symm k).1.1 * (1 / 64) := by
    have h := (hGeom (pK x k) (bK x k)).2.1 (rK x k); rwa [hkOf_eq] at h
  have hw_in (x : SwFinalGroupFPosIdx Sel) (k : Fin (D_wall x).m) : ‖(D_wall x).w k‖ + (D_wall x).R_bad k < R_src x := by
    let i := ((eB x).symm k).1.1
    have htri := norm_add_le ((D_wall x).w k - pPt x i) (pPt x i); rw [sub_add_cancel] at htri
    linarith [hD_rb x k, hk_bd x i, ha_R x i, ha0 x i]
  have hw_disj (x : SwFinalGroupFPosIdx Sel) : Pairwise fun k₁ k₂ : Fin (D_wall x).m => (D_wall x).R_bad k₁ + (D_wall x).R_bad k₂ < ‖(D_wall x).w k₁ - (D_wall x).w k₂‖ := by
    intro k₁ k₂ hne
    by_cases hsame : ((eB x).symm k₁).1 = ((eB x).symm k₂).1
    · have hrne : (eB x).symm k₁ ≠ (eB x).symm k₂ := fun h => hne ((eB x).symm.injective h)
      rcases h1 : (eB x).symm k₁ with ⟨b₁, r₁⟩; rcases h2 : (eB x).symm k₂ with ⟨b₂, r₂⟩
      rw [h1, h2] at hsame hrne; dsimp at hsame; subst hsame
      dsimp only [D_wall, swFinalA0C4_sigma_patchData]; rw [h1, h2]
      exact (hGeom (pB x b₁) b₁.2).2.2.1 (fun h => hrne (by subst h; rfl))
    · let i₁ := ((eB x).symm k₁).1.1; let i₂ := ((eB x).symm k₂).1.1
      have hdist := swA0B5B_disj_ball_dist (by linarith [ha0 x i₁]) (by linarith [ha0 x i₂]) (ha_sep x fun h => hsame (Subtype.ext h))
      have htri : ‖pPt x i₁ - pPt x i₂‖ ≤ ‖(D_wall x).w k₁ - pPt x i₁‖ + ‖(D_wall x).w k₁ - (D_wall x).w k₂‖ + ‖(D_wall x).w k₂ - pPt x i₂‖ := by
        linarith [norm_sub_le_norm_sub_add_norm_sub (pPt x i₁) ((D_wall x).w k₁) (pPt x i₂),
          norm_sub_le_norm_sub_add_norm_sub ((D_wall x).w k₁) ((D_wall x).w k₂) (pPt x i₂), norm_sub_rev (pPt x i₁) ((D_wall x).w k₁)]
      linarith [hD_rb x k₁, hD_rb x k₂, hk_bd x i₁, hk_bd x i₂, ha0 x i₁, ha0 x i₂]
  have hw_avoid_col (x : SwFinalGroupFPosIdx Sel) (k : Fin (D_wall x).m) (j : Fin (swFinalGroupF_g Sel x)) :
      (D_wall x).R_bad k + (1 + εP x j) * δR x j < ‖(D_wall x).w k - uC x j‖ := by
    let i := ((eB x).symm k).1.1; let ij := swFinalGroupF_parent Sel x j
    by_cases hij : ij = i
    · have h := (hGeom (pK x k) (bK x k)).2.2.2.1 (rK x k) (flO (swFinalGroupF_isPos Sel x j)) rfl
      rw [hkOf_eq] at h
      have hrad : (1 + εP x j) * δR x j = k_exp x i * ((1 + 1 / 512) * (17 / 16) * swFinalA0C4RhoS) := by
        dsimp only [εP, δR, swFinalGroupA3_eps, swFinalGroupA3_germRadius, swFinalA0C4RhoS]; rw [show swFinalGroupF_parent Sel x j = i from hij]; ring
      have hcen : uC x j = pPt x i + k_exp x i • flO (swFinalGroupF_isPos Sel x j) := by
        dsimp only [uC, flO, swFinalGroupA3_germCenter, pPt]; rw [show swFinalGroupF_parent Sel x j = i from hij]
      rw [hrad, hcen]; exact h
    · have hdist := swA0B5B_disj_ball_dist (by linarith [ha0 x i]) (by linarith [ha0 x ij]) (ha_sep x (Ne.symm hij))
      have hfn : ‖flO (swFinalGroupF_isPos Sel x j)‖ = (9 / 2 : ℝ) * (1 / 4096) := by
        have hsq : ‖flO (swFinalGroupF_isPos Sel x j)‖ ^ 2 = ((9 / 2 : ℝ) * (1 / 4096)) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; dsimp only [flO]; unfold swFinalGroupA3_flankOffset; cases swFinalGroupF_isPos Sel x j <;> simp
        nlinarith [norm_nonneg (flO (swFinalGroupF_isPos Sel x j))]
      have hoff : ‖uC x j - pPt x ij‖ = k_exp x ij * ((9 / 2 : ℝ) * (1 / 4096)) := by
        dsimp only [uC, swFinalGroupA3_germCenter, pPt]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hk_bd x ij).1.le, hfn]
      have htri : ‖pPt x i - pPt x ij‖ ≤ ‖(D_wall x).w k - pPt x i‖ + ‖(D_wall x).w k - uC x j‖ + ‖uC x j - pPt x ij‖ := by
        linarith [norm_sub_le_norm_sub_add_norm_sub (pPt x i) ((D_wall x).w k) (pPt x ij),
          norm_sub_le_norm_sub_add_norm_sub ((D_wall x).w k) (uC x j) (pPt x ij), norm_sub_rev (pPt x i) ((D_wall x).w k)]
      dsimp only [εP, δR, swFinalGroupA3_eps, swFinalGroupA3_germRadius]
      linarith [hD_rb x k, hk_bd x i, hk_bd x ij, ha0 x i, ha0 x ij, hoff]
  have hPatch_geom (x : SwFinalGroupFPosIdx Sel) (k : Fin (D_wall x).m) (u' : ClosedD2) (hle : ‖u'.1 - (D_wall x).w k‖ ≤ (D_wall x).R_out k) :
      ‖u'.1‖ < R_src x ∧ ∀ j, δR x j ≤ ‖u'.1 - uC x j‖ :=
    ⟨by have htri := norm_add_le (u'.1 - (D_wall x).w k) ((D_wall x).w k); rw [sub_add_cancel] at htri; linarith [hw_in x k, (hWall_ord x k).2.2.2],
     fun j => by
      have htri := norm_sub_le_norm_sub_add_norm_sub ((D_wall x).w k) u'.1 (uC x j); rw [norm_sub_rev ((D_wall x).w k) u'.1] at htri
      have hδ0 : 0 < δR x j := mul_pos (hk_bd x (swFinalGroupF_parent Sel x j)).1 (by norm_num)
      have hε0 : 0 < εP x j := by dsimp only [εP, swFinalGroupA3_eps]; norm_num
      nlinarith [hw_avoid_col x k j, (hWall_ord x k).2.2.2]⟩
  refine ⟨fun x k u' hu' => by
    obtain ⟨hwU, hw2, heq, hw3, _, _⟩ := hPatch_gt x k u' hu'
    have hpg := hPatch_geom x k u' (by simpa [mem_closedBall, dist_eq_norm] using hu')
    exact ⟨hpg.1, hpg.2, pB x ((eB x).symm k).1, _, hwU, hw2, hw3, heq⟩, hCore_clear, ?_⟩
  intro C_shr hCshr_core hOut_shr x
  let pb (k : Fin (D_wall x).m) := (pk (pK x k)).hpar_bd (bK x k) (rK x k)
  let gg (k : Fin (D_wall x).m) := (hGeom (pK x k) (bK x k)).2.2.2.2
  refine ⟨fun k => (hWall_ord x k).1, fun k => (hWall_ord x k).2.1, fun k => (hWall_ord x k).2.2.1, fun k => (hWall_ord x k).2.2.2,
    hw_in x, hw_disj x, hw_avoid_col x,
    fun k => (pb k).1, fun k => (pb k).2.1, fun k => (pb k).2.2.1, fun k => (pb k).2.2.2.1, fun k => (pb k).2.2.2.2,
    fun k => (gg k).1 (rK x k), fun k => (gg k).2.1 (rK x k), fun k => (gg k).2.2.1 (rK x k), fun k => (gg k).2.2.2.1 (rK x k),
    fun k => (gg k).2.2.2.2.1 (rK x k), fun k => (gg k).2.2.2.2.2.1 (rK x k), fun k => (gg k).2.2.2.2.2.2.1 (rK x k), ?_,
    fun k => (gg k).2.2.2.2.2.2.2 (rK x k), ?_, hOut_shr x⟩
  · intro k u' hu'
    let bk := (eB x).symm k; let p := pB x bk.1; let Tu' := swA0B5BAffRefl (τ_u p) p.2.1.1 u'
    have hu'_lt1 : ‖u'‖ < 1 := by
      have htri := norm_add_le (u' - (D_wall x).w k) ((D_wall x).w k); rw [sub_add_cancel] at htri
      linarith [hw_in x k, hR_lt1 x, (hWall_ord x k).2.2.2]
    let uD : ClosedD2 := ⟨u', mem_closedBall_zero_iff.mpr hu'_lt1.le⟩
    have huD_in : uD.1 ∈ closedBall ((D_wall x).w k) ((D_wall x).R_out k) := by rw [mem_closedBall, dist_eq_norm]; exact hu'.le
    obtain ⟨_, _, hcore_eq, _, hw3_le, hz2_Ioo⟩ := hPatch_gt x k uD huD_in
    have hshr_pt : (C_shr x).disc.extMap (euc2ProdToEuc4 (u', 0)) = (D_cap x).disc.core uD := by
      rw [← hCshr_core x k uD huD_in]; exact (C_shr x).disc.extMap_eq (uD, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hshr_pt, hcore_eq]
    have hpar := (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).2.2
    have hPE := hPar_eq p bk.1.2
    have hCC := (pk p).hcore_clear bk.1.2 (h_y p) (hPush p).1 (hPush p).2.2.1 (hPush p).2.1 (hhy_uniq p bk.1.2)
    have hTu'_lt : ‖Tu' - (D2 p).w bk.2‖ < (D2 p).R_out bk.2 := by rw [hAff_dist p bk.2 u']; exact hu'
    cases hk : S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 with
    | localFill => exfalso; dsimp only [swFinalGroupA4Tor] at hk; unfold SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus at hpar; rw [hk] at hpar; exact hpar
    | parallelTorus l sgn α ρ hα16 hρ0 hρ32 hA hB_k =>
      rw [hk] at hPE hCC
      let u_loc : Euc 2 := swA0B5BRefl2CLM (τ_u p) ((k_exp x bk.1.1)⁻¹ • (u' - p.2.1.1))
      have heval := swA0B5B_bPartner_eval_eq (fun s₁ s₂ r_v u hr hu => hΦsub_B p s₁ s₂ r_v u hr hu bk.1.2)
        hPE (hc_bd p).1 (htp_B p bk.1.2).1 (htp_B p bk.1.2).2 (u_loc 0 / (9 * swFinalA0C4RhoS)) (h_y p (u_loc 1)) hz2_Ioo hw3_le
      rw [heval]
      have h1 := hCC.1 bk.2 Tu' hTu'_lt
      rw [(hRefl_loc x bk.1.1 u').2] at h1
      have hf (v : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (v, 0)) = v := by ext t; fin_cases t <;> rfl
      have hs (v : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (v, 0)) = 0 := by ext t; fin_cases t <;> rfl
      change swFinalA0CShiftedRealWallChart Qv ((Dr p).l_of bk.2) ((Dr p).θ_of bk.2) ((Dr p).θ₀_of bk.2)
          ((Dr p).e_of bk.2) ((Dr p).ε_n bk.2) ((Dr p).ru_of bk.2) ((Dr p).ww_of bk.2)
          ((Dr p).g₀_of bk.2) ((Dr p).g₁_of bk.2) (euc2ProdToEuc4 (u', 0)) = _
      unfold swFinalA0CShiftedRealWallChart at h1 ⊢
      rw [hf, hs] at h1 ⊢
      exact h1
  · intro k u' hu'
    rw [hCshr_core x k u' (Metric.closedBall_subset_closedBall (hWall_ord x k).2.2.1.le hu'.1)]
    have hle : ‖u'.1 - (D_wall x).w k‖ ≤ (D_wall x).R_mid k := by simpa [mem_closedBall, dist_eq_norm] using hu'.1
    have hpg := hPatch_geom x k u' (hle.trans (hWall_ord x k).2.2.1.le)
    refine hCore_clear x u' (hpg.1.trans (hR_lt1 x)) hpg.2 fun k' => ?_
    by_cases hkk' : k' = k
    · subst hkk'; exact hu'.2
    · rw [Metric.mem_ball, dist_eq_norm, not_lt]
      have htri := norm_sub_le_norm_sub_add_norm_sub ((D_wall x).w k) u'.1 ((D_wall x).w k')
      rw [norm_sub_rev ((D_wall x).w k) u'.1] at htri
      linarith [hw_disj x (Ne.symm hkk'), (hWall_ord x k).2.2.1, (hWall_ord x k).2.2.2,
        (hWall_ord x k').2.1, (hWall_ord x k').2.2.1, (hWall_ord x k').2.2.2]

end BPartnerWallSpecCombine

#print axioms Poincare4DModern.Core.swFinalGroupA0B5B_select_allCrossing_wallParams_and_patchData

end Poincare4DModern.Core
