/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B5F1_Stage1BundleAndCollarHelper4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Group A0B5F: Stage-2 Core Push & R1-D Wall/Rim/Keep/Core Helper (`τ_u`-Aware) -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Stage2CorePushHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
  {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

private lemma a0b5f_mem_Bpush_of_u64 {c₁ : ℝ} (hc1 : |c₁| ≤ 3 / 8) {u_loc : Euc 2} (hu : ‖u_loc‖ ≤ 1 / 64) :
    WithLp.toLp 2 ![(0 : ℝ), c₁ + u_loc 0, 5 / 4, u_loc 1] ∈
      {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 21 / 32 ∧ |z 2| < 43 / 32 ∧ |z 3| < 21 / 16} := by
  have hu0 : |u_loc 0| ≤ 1 / 64 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u_loc 0).trans hu
  have hu1 : |u_loc 1| ≤ 1 / 64 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u_loc 1).trans hu
  refine ⟨by norm_num, ?_, by norm_num, ?_⟩
  · change |c₁ + u_loc 0| < 21 / 32; exact (abs_add_le c₁ (u_loc 0)).trans_lt (by linarith)
  · change |u_loc 1| < 21 / 16; linarith

/-- **Stage-2 Core Push + R1-D Wall Selector + Rim/Keep/Core Helper (`τ_u`-Aware)**. -/
theorem swFinalGroupA0B5F_stage2_corePush_and_helpers
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    {Z_out_env : Set M}
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {a k_exp : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ}
    {t_p lam c_tot : S2BPuncIdx Sel → ℝ}
    {W_cross : S2BPuncIdx Sel → Set M} {Φ_sub Φ_ch : S2BPuncIdx Sel → Euc4 → M} {Z_flank : Set M}
    {D_1 : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {τ_u σ_n : S2BPuncIdx Sel → Bool} {scale_1 : S2BPuncIdx Sel → ℝ}
    (B1 : SwFinalA0B5Stage1Bundle (sep := sep) (R := R) (CA_ext := CA_ext) (CB_ext := CB_ext)
      Z_out_env R_src a k_exp t_p lam c_tot W_cross Φ_sub Φ_ch Z_flank D_1 τ_u σ_n scale_1)
    (hD1_away_disj_push : ∀ (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
      let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
      let c₁ : ℝ := swFinalGroupA4CenterZ1 Sel p
      (∀ j : Fin (swFinalGroupF_g Sel x),
        swFinalGroupA3_germRadius Sel k_exp x j ≤ ‖u'.1 - swFinalGroupA3_germCenter Sel k_exp x j‖) →
      k_exp x i * (3 / 80 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ →
      ∀ w ∈ swFinalGroupA4Usub, w 0 = 0 → |w 2| < 43 / 32 → (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ →
        ¬(w 1 = c₁ ∧ w 3 = 0 ∧ 1 ≤ w 2) → (w 2 < 19 / 16 ∨ ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ < 1 / 64) →
        (D_1 x).disc.core u' ≠ Φ_ch p w) :
    let u := swFinalGroupA3_germCenter Sel k_exp
    let δ := swFinalGroupA3_germRadius Sel k_exp
    let ε_p := swFinalGroupA3_eps Sel
    ∃ (D_wall : SwFinalGroupFPosIdx Sel → SwFinalA0CWallPatchData Qv.Q.S.κ)
      (D_cap : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
      (scale : S2BPuncIdx Sel → ℝ),
      SwFinalGroupA3CollarFields Sel R_src u δ ε_p ∧
      (∀ p, 0 < scale p ∧ scale p ≤ 1 / 8192) ∧
      (∀ x (k : Fin (D_wall x).m), 0 < (D_wall x).r_bad k ∧ (D_wall x).r_bad k < (D_wall x).R_mid k ∧
        (D_wall x).R_mid k < (D_wall x).R_out k ∧ (D_wall x).R_out k < (D_wall x).R_bad k) ∧
      (∀ x, Set.InjOn (D_cap x).disc.extMap
        (handleToEuc4 '' {p_h : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p_h.1 : Euc 2) - u x j‖})) ∧
      (∀ x (p_h : StandardHandle), G.r_col x.1 ≤ ‖p_h.1.1‖ →
        ∃ v' : ClosedD2, (D_cap x).disc.framing p_h = (G.C x.1).disc.framing (p_h.1, v')) ∧
      (∀ x (u' : ClosedD2), (∀ i, k_exp x i * (3 / 80 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖) →
        (D_cap x).disc.core u' = (D_1 x).disc.core u') ∧
      (∀ x (j : Fin (swFinalGroupF_g Sel x)) (p_h : StandardHandle),
        p_h.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j) → δ x j ≤ ‖p_h.1.1 - u x j‖ →
        let sl := swFinalGroupF_slot Sel x j
        ∃ w ∈ swFinalGroupA4Usub, (D_cap x).disc.framing p_h = Φ_sub sl.2 w ∧
          |w 0| ≤ 1 / 1024 ∧ |w 1 - (if xor sl.1 (τ_u sl.2) then (1 / 2 : ℝ) else -(1 / 2))| ≤ 1 / 256 ∧
          3 / 8 < |w 1| ∧ |w 1| < 5 / 8 ∧ (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ ∧
          ‖euc4SndCLM w‖ ≤ (17 / 16 : ℝ) * (1 + 1 / 512) ∧
          (‖p_h.1.1 - u x j‖ = (1 + ε_p x j) * δ x j → ‖euc4SndCLM w‖ = (1 + 1 / 512) * (17 / 16))) ∧
      (∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
        let sl := swFinalGroupF_slot Sel x j; let s_sig : ℝ := if σ_n sl.2 then 1 else -1
        let δ_r : ℝ := (1 / 512 : ℝ) * (scale sl.2 / 9)
        (D_cap x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) =
          Φ_sub sl.2 (WithLp.toLp 2 ![scale sl.2 * q.1.2.1 0,
            if xor sl.1 (τ_u sl.2) then (1 / 2 : ℝ) + s_sig * δ_r * q.1.2.1 1 else -(1 / 2) - s_sig * δ_r * q.1.2.1 1,
            if sl.1 then (17 / 16 : ℝ) * q.1.1.1 0 else -((17 / 16 : ℝ) * q.1.1.1 0), (17 / 16 : ℝ) * q.1.1.1 1])) ∧
      (∀ x (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
        (∀ j, δ x j ≤ ‖u'.1 - u x j‖) → ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ < k_exp x i * (3 / 80 : ℝ) →
        let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
        ∃ w ∈ swFinalGroupA4Usub, (D_cap x).disc.core u' = Φ_ch p w ∧ w 0 = 0 ∧ (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ ∧
          ((∀ j, (1 + ε_p x j) * δ x j ≤ ‖u'.1 - u x j‖) → (17 / 16 : ℝ) < ‖euc4SndCLM w‖) ∧
          Φ_ch p w ∉ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core) ∧
      (∀ x (k : Fin (D_wall x).m) (u' : ClosedD2), u'.1 ∈ closedBall ((D_wall x).w k) ((D_wall x).R_out k) →
        ‖u'.1‖ < R_src x ∧ (∀ j, δ x j ≤ ‖u'.1 - u x j‖) ∧
        ∃ p w, w ∈ swFinalGroupA4Usub ∧ (147 / 128 : ℝ) < w 2 ∧ 1 / 2 < |w 3| ∧ (D_cap x).disc.core u' = Φ_sub p w) ∧
      (∀ x (u' : ClosedD2), ‖u'.1‖ < 1 → (∀ j, δ x j ≤ ‖u'.1 - u x j‖) →
        (∀ k : Fin (D_wall x).m, u'.1 ∉ Metric.ball ((D_wall x).w k) ((D_wall x).r_bad k)) →
        (D_cap x).disc.core u' ∉ v6StepDKbB Qv) ∧
      (∀ C_shr : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1),
        (∀ x (k : Fin (D_wall x).m) (u' : ClosedD2), u'.1 ∈ closedBall ((D_wall x).w k) ((D_wall x).R_out k) →
          (C_shr x).disc.core u' = (D_cap x).disc.core u') →
        (∀ x (u' : Euc 2), ‖u'‖ < 1 → (∀ j, δ x j ≤ ‖u' - u x j‖) →
          (∀ k : Fin (D_wall x).m, (D_wall x).R_mid k ≤ ‖u' - (D_wall x).w k‖) →
          ∀ v : ClosedD2, (C_shr x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) →
        ∀ x, SwFinalA0CWallPatchSpec (C_shr x) (R_src x) (u x) (δ x) (ε_p x) (D_wall x)) := by
  classical
  intro u δ ε_p
  have hc1_38 (p : S2BPuncIdx Sel) : |swFinalGroupA4CenterZ1 Sel p| ≤ 3 / 8 := by
    unfold swFinalGroupA4CenterZ1; split_ifs <;> norm_num
  have hΦch_pw : Pairwise (Disjoint on fun p : S2BPuncIdx Sel => Φ_ch p '' swFinalGroupA4Usub) := by
    intro p q hpq; change Disjoint (Φ_ch p '' swFinalGroupA4Usub) (Φ_ch q '' swFinalGroupA4Usub)
    rw [B1.hΦch_img p, B1.hΦch_img q]; exact B1.hpw hpq
  have htp_B (p : S2BPuncIdx Sel) (hB : swFinalGroupA4IsB Sel p = true) : -(5 / 4 : ℝ) ≤ t_p p ∧ t_p p ≤ -(3 / 4) := by
    have h := B1.htp p; unfold swFinalGroupA4IsB at hB
    have hL : ((Sel.partner p.1 p.2).1).2.1.isLeft = false := by cases h' : ((Sel.partner p.1 p.2).1).2.1 <;> simp_all
    rw [hL] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨by linarith [(B1.hlam p).1], by linarith [(B1.hlam p).1]⟩
  obtain ⟨u₁_star, R_s, ε_y, D_wall, hWp, hWall_ord, hConsume⟩ :=
    swFinalGroupA0B5B_select_allCrossing_wallParams_and_patchData (hLift := hLift) (Sel := Sel)
      hCorner_pw hKind R_src a (fun x => (B1.hR x).2.2) B1.ha0 B1.ha_R B1.ha_sep k_exp B1.hk_bd τ_u c_tot t_p lam B1.hct htp_B
  have hPushEx (p : S2BPuncIdx Sel) :=
    swFinalGroupA0B4_cartesian_slowDrop_torPush (Φ_ch p) (hc1_38 p) (B1.hΦch_cd p) (B1.hΦch_bij p) (B1.hΦch_inj p)
      (hWp p).1 (hWp p).2.1 (hWp p).2.2.1 (hWp p).2.2.2.1 (hWp p).2.2.2.2.1 (hWp p).2.2.2.2.2.1
      (hWp p).2.2.2.2.2.2.1 (hWp p).2.2.2.2.2.2.2
  choose h_y Φ_push _ hhy_odd _ hhy_mid hhy_Ioo _ hPush_out hPush_maps hPush_idHi hPush_pos hPush_neg hPush_kept hPush_box using hPushEx
  let pOf (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
  have hCollar : SwFinalGroupA3CollarFields Sel R_src u δ ε_p :=
    (swFinalGroupA3_multiGlue05_germScaled_collarFields Sel (fun x => (B1.hR x).1) (fun x => (B1.hR x).2.2)
      B1.ha0 B1.ha_R B1.ha_sep (fun x i => (B1.hk_bd x i).1) (fun x i => by nlinarith [(B1.hk_bd x i).1, (B1.hk_bd x i).2.2])).1
  have hOne (x : SwFinalGroupFPosIdx Sel) :=
    s1bp_stage2_corePush h04A B1.hR B1.ha0 B1.ha_R B1.ha_sep B1.hΦch_cd B1.hΦch_inj hΦch_pw B1.hΦch_cleanK B1.hBdy_ch
      hPush_out hPush_maps hPush_idHi hPush_pos hPush_neg
      (fun p s₁ ul hs1 hul hP hM =>
        let ⟨w, hwU, hwE, hw0, _, hw17, hwSig, _⟩ := hPush_kept p s₁ ul hs1 hul hP hM
        ⟨w, hwU, hwE, hw0, hw17, hwSig⟩)
      B1.hk_bd B1.hD1_fr_col B1.hD1_germ B1.hD1_inj_out
      (fun x' i u' hE hOut w hwU hw0 _ hw2 hw17 hwSig hnotHi _ =>
        hD1_away_disj_push x' i u' hE hOut w hwU hw0 hw2 hw17 hwSig hnotHi) x
  choose D_cap ρ_2 hρ2 hD_fr_in hD_core_out hD_col_fib hD_inj using hOne
  let scale (p : S2BPuncIdx Sel) : ℝ :=
    let x : SwFinalGroupFPosIdx Sel := ⟨p.1, Finset.ne_empty_of_mem p.2.2⟩
    ρ_2 x ((swFinalGroupF_puncEquiv Sel x).symm p.2) * scale_1 p
  have hscale_bd (p : S2BPuncIdx Sel) : 0 < scale p ∧ scale p ≤ 1 / 8192 := by
    let x : SwFinalGroupFPosIdx Sel := ⟨p.1, Finset.ne_empty_of_mem p.2.2⟩
    let i := (swFinalGroupF_puncEquiv Sel x).symm p.2
    exact ⟨mul_pos (hρ2 x i).1 (B1.hscale1_bd p).1, (mul_le_of_le_one_left (B1.hscale1_bd p).1.le (hρ2 x i).2).trans (B1.hscale1_bd p).2⟩
  have hGerm (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) (u_loc : Euc 2) (v : ClosedD2) (hu_loc : ‖u_loc‖ < 3 / 80) :
      let p : S2BPuncIdx Sel := pOf x i; let s_u : ℝ := if τ_u p then -1 else 1; let s_sig : ℝ := if σ_n p then 1 else -1
      (D_cap x).disc.extMap (euc2ProdToEuc4 ((swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_loc, v.1)) =
        Φ_push p (Φ_ch p (WithLp.toLp 2 ![scale p * v.1 0, swFinalGroupA4CenterZ1 Sel p + s_u * u_loc 0,
          5 / 4 - s_sig * ((1 / 512 : ℝ) * scale p) * v.1 1, u_loc 1])) := by
    intro p s_u s_sig; have hk0 := (B1.hk_bd x i).1
    have hdist : ‖((swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_loc) - (swFinalGroupF_puncEquiv Sel x i).1.1‖ < k_exp x i * (3 / 80 : ℝ) := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hk0.le]; exact mul_lt_mul_of_pos_left hu_loc hk0
    have hu_in : (swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_loc ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]; have htri := norm_add_le (swFinalGroupF_puncEquiv Sel x i).1.1 (k_exp x i • u_loc)
      rw [norm_smul, Real.norm_of_nonneg hk0.le] at htri; nlinarith [B1.ha_R x i, (B1.hR x).2.2, (B1.hk_bd x i).2.2, B1.ha0 x i]
    let pH : StandardHandle := (⟨(swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_loc, hu_in⟩, v)
    change (D_cap x).disc.extMap (handleToEuc4 pH) = _; rw [(D_cap x).disc.extMap_eq, hD_fr_in x i pH hdist]
    have hv_in : ρ_2 x i • v.1 ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ2 x i).1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hρ2 x i).2).trans (mem_closedBall_zero_iff.mp v.2)
    have hsc : scale p = ρ_2 x i * scale_1 p := by dsimp only [scale, p, pOf]; simp
    have h1 := B1.hD1_germ x i u_loc ⟨ρ_2 x i • v.1, hv_in⟩ hu_loc.le
    change Φ_push p ((D_1 x).disc.extMap (euc2ProdToEuc4 ((swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_loc, ρ_2 x i • v.1))) = _
    rw [h1]; congr 2; ext k; fin_cases k
    · simp [hsc, p, pOf]; ring
    · simp [p, pOf, s_u]
    · dsimp [s_sig, p, pOf]
      have hsc' : scale ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ = ρ_2 x i * scale_1 ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ := hsc
      rw [hsc']; ring
    · simp
  have hFlankRefl (p : S2BPuncIdx Sel) (b : Bool) :
      swA0B5BRefl2CLM (τ_u p) (swFinalGroupA3_flankOffset b) = swFinalGroupA3_flankOffset (xor b (τ_u p)) := by
    ext t; fin_cases t
    · change swA0B5BRefl2CLM (τ_u p) _ 0 = _; rw [swA0B5BRefl2CLM_apply0]; cases τ_u p <;> cases b <;> simp [swFinalGroupA3_flankOffset]
    · change swA0B5BRefl2CLM (τ_u p) _ 1 = _; rw [swA0B5BRefl2CLM_apply1]; cases τ_u p <;> cases b <;> simp [swFinalGroupA3_flankOffset]
  have hS2Hyp : SwFinalA0B5BStage2HypTau (Qv := Qv) (S1 := S1) (sep := sep) (G := G) Sel k_exp τ_u c_tot t_p lam
      u₁_star R_s ε_y D_cap h_y Φ_push Φ_sub Φ_ch :=
    { hΦch_inj := B1.hΦch_inj, hΦch_eq := B1.hΦch_eq,
      hΦch_4reg := fun p w hwU hgt1 h4 => B1.hΦch_wall5 p w hwU hgt1 (by
        rcases h4 with h38 | h2 | h3 | h23
        · rcases le_abs.mp h38 with h | h; exact Or.inr (Or.inl (by linarith)); exact Or.inl (by linarith)
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h23)))),
      hΦsub_A := B1.hAwall,
      hΦsub_B := fun p s₁ s₂ r_v u hr hu hB => (B1.hEval p s₁ s₂ r_v u hr hu).2 hB,
      hPar_eq := fun p _ => by
        cases hk : S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 with
        | localFill => trivial
        | parallelTorus l sgn α ρ hα hρ0 hρ hA hB => exact B1.hParEq p l sgn α ρ hα hρ0 hρ hA hB hk,
      hDcap_out := fun x u' hu' hfar => by rw [hD_core_out x u' hfar]; exact B1.hD1_out_clear_v6 x u' hu' hfar,
      hDcap_germ := fun x i u_loc hu_loc => by simpa using hGerm x i u_loc ⟨0, mem_closedBall_self zero_le_one⟩ hu_loc,
      hPush := fun p => ⟨hhy_odd p, hhy_mid p, hhy_Ioo p, hPush_idHi p,
        fun s₁ u_loc hs1 hu64 hP hM =>
          let ⟨w, hwU, hwE, _, _, hw17, _, hCase⟩ := hPush_kept p s₁ u_loc hs1 hu64 hP hM; ⟨w, hwU, hwE, hw17, hCase⟩,
        hPush_box p⟩ }
  obtain ⟨hPatch_gt, hCore_v6_Dcap, hBuildSpec_Dcap⟩ := hConsume D_cap h_y Φ_push Φ_sub Φ_ch hS2Hyp
  refine ⟨D_wall, D_cap, scale, hCollar, hscale_bd, hWall_ord, hD_inj, hD_col_fib, hD_core_out,
    ?_, fun x j q => swA0B5F_rim_eval_of_germ hscale_bd B1.hΦch_eq hPush_pos hPush_neg hGerm x j q,
    ?_, hPatch_gt, hCore_v6_Dcap, hBuildSpec_Dcap⟩
  · intro x j p_h hp hge sl; let i := swFinalGroupF_parent Sel x j; let b := swFinalGroupF_isPos Sel x j
    let b' : Bool := xor b (τ_u sl.2)
    have hk0 := (B1.hk_bd x i).1; have hsl_eq : sl = (b, pOf x i) := rfl
    let u_raw : Euc 2 := (k_exp x i)⁻¹ • (p_h.1.1 - (swFinalGroupF_puncEquiv Sel x i).1.1)
    let u_loc : Euc 2 := swA0B5BRefl2CLM (τ_u sl.2) u_raw
    have hdu : u_raw - swFinalGroupA3_flankOffset b = (k_exp x i)⁻¹ • (p_h.1.1 - u x j) := by
      simp only [u_raw, u, swFinalGroupA3_germCenter, i, b, sub_add_eq_sub_sub, smul_sub, inv_smul_smul₀ hk0.ne']
    have hdu_refl : ‖u_loc - swFinalGroupA3_flankOffset b'‖ = ‖u_raw - swFinalGroupA3_flankOffset b‖ := by
      rw [← hFlankRefl sl.2 b, show u_loc - swA0B5BRefl2CLM (τ_u sl.2) (swFinalGroupA3_flankOffset b) =
        swA0B5BRefl2CLM (τ_u sl.2) (u_raw - swFinalGroupA3_flankOffset b) by rw [map_sub], swA0B5BRefl2CLM_norm]
    have hdu_lo : (17 / 16 : ℝ) * (1 / 4096) ≤ ‖u_loc - swFinalGroupA3_flankOffset b'‖ := by
      rw [hdu_refl, hdu, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk0.le), le_inv_mul_iff₀ hk0]
      dsimp only [δ, swFinalGroupA3_germRadius] at hge; linarith
    have hdu_hi : ‖u_loc - swFinalGroupA3_flankOffset b'‖ ≤ (1 + 1 / 512) * (17 / 16) * (1 / 4096) := by
      rw [hdu_refl, hdu, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk0.le), inv_mul_le_iff₀ hk0]
      rw [Metric.mem_closedBall, dist_eq_norm] at hp; dsimp only [δ, ε_p, swFinalGroupA3_germRadius, swFinalGroupA3_eps] at hp; linarith
    have hraw_lt : ‖u_raw‖ < 3 / 80 := by
      have hfn : ‖swFinalGroupA3_flankOffset b‖ = (9 / 2 : ℝ) * (1 / 4096) := by
        have hsq : ‖swFinalGroupA3_flankOffset b‖ ^ 2 = ((9 / 2 : ℝ) * (1 / 4096)) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; unfold swFinalGroupA3_flankOffset; cases b <;> simp
        nlinarith [norm_nonneg (swFinalGroupA3_flankOffset b)]
      have htri := norm_add_le (u_raw - swFinalGroupA3_flankOffset b) (swFinalGroupA3_flankOffset b)
      rw [sub_add_cancel] at htri; linarith
    have hrep : p_h.1.1 = (swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_raw := by
      dsimp only [u_raw]; rw [smul_inv_smul₀ hk0.ne', add_sub_cancel]
    let s₁ := scale (pOf x i) * p_h.2.1 0
    let dv := -((if σ_n (pOf x i) then (1 : ℝ) else -1) * ((1 / 512 : ℝ) * scale (pOf x i)) * p_h.2.1 1)
    have hfr_eq : (D_cap x).disc.framing p_h = Φ_push (pOf x i) (Φ_ch (pOf x i) (WithLp.toLp 2 ![s₁,
        swFinalGroupA4CenterZ1 Sel (pOf x i) + u_loc 0, 5 / 4 + dv, u_loc 1])) := by
      rw [← (D_cap x).disc.extMap_eq]; change (D_cap x).disc.extMap (euc2ProdToEuc4 (p_h.1.1, p_h.2.1)) = _
      rw [hrep, hGerm x i u_raw p_h.2 hraw_lt]
      refine congrArg (Φ_push (pOf x i)).toHomeomorph (congrArg (Φ_ch (pOf x i)) ?_)
      ext k; fin_cases k
      · simp [s₁, pOf]
      · simp [u_loc, hsl_eq, swA0B5BRefl2CLM_apply0]
      · dsimp [dv]; ring
      · simp [u_loc, hsl_eq, swA0B5BRefl2CLM_apply1]
    have hv0 : |p_h.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p_h.2.1 0).trans (mem_closedBall_zero_iff.mp p_h.2.2)
    have hv1 : |p_h.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p_h.2.1 1).trans (mem_closedBall_zero_iff.mp p_h.2.2)
    have hs1_1024 : |s₁| ≤ 1 / 1024 := by dsimp only [s₁]; rw [abs_mul, abs_of_pos (hscale_bd (pOf x i)).1]; nlinarith [(hscale_bd (pOf x i)).2, abs_nonneg (p_h.2.1 0)]
    have hdv_bd : |dv| ≤ 1 / 8192 := by
      dsimp only [dv]; rw [abs_neg, abs_mul, abs_mul, abs_of_pos (mul_pos (by norm_num) (hscale_bd (pOf x i)).1)]
      have hss : |if σ_n (pOf x i) then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
      rw [hss, one_mul]; nlinarith [(hscale_bd (pOf x i)).1, (hscale_bd (pOf x i)).2, abs_nonneg (p_h.2.1 1)]
    let w : Euc4 := if b' then WithLp.toLp 2 ![s₁, 1 / 2 - dv / 9, (u_loc 0 - (9 / 2) * (1 / 4096)) / (1 / 4096), u_loc 1 / (1 / 4096)]
      else WithLp.toLp 2 ![s₁, -(1 / 2) + dv / 9, -((u_loc 0 + (9 / 2) * (1 / 4096)) / (1 / 4096)), u_loc 1 / (1 / 4096)]
    have hfe : (D_cap x).disc.framing p_h = Φ_ch sl.2 w := by
      rw [hfr_eq, hsl_eq]; cases hb' : b'
      · rw [hb'] at hdu_hi; simp only [w, hb', Bool.false_eq_true, ↓reduceIte]
        exact hPush_neg (pOf x i) u_loc s₁ dv (by simpa [swFinalGroupA3_flankOffset] using hdu_hi) (hs1_1024.trans (by norm_num)) hdv_bd
      · rw [hb'] at hdu_hi; simp only [w, hb', ↓reduceIte]
        exact hPush_pos (pOf x i) u_loc s₁ dv (by simpa [swFinalGroupA3_flankOffset] using hdu_hi) (hs1_1024.trans (by norm_num)) hdv_bd
    have hsnd_eq : ‖euc4SndCLM w‖ = 4096 * ‖u_loc - swFinalGroupA3_flankOffset b'‖ := by
      have hsq : ‖euc4SndCLM w‖ ^ 2 = (4096 * ‖u_loc - swFinalGroupA3_flankOffset b'‖) ^ 2 := by
        rw [s1bp_snd_norm_sq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        dsimp only [w, swFinalGroupA3_flankOffset]; cases b' <;> (simp [Real.norm_eq_abs, sq_abs]; ring)
      nlinarith [norm_nonneg (euc4SndCLM w), norm_nonneg (u_loc - swFinalGroupA3_flankOffset b')]
    have hw1_off : |w 1 - (if b' then (1 / 2 : ℝ) else -(1 / 2))| ≤ 1 / 256 := by
      dsimp only [w]; cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
      · rw [show -(1 / 2) + dv / 9 - -(1 / 2) = dv / 9 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9)]; linarith
      · rw [show (1 / 2 : ℝ) - dv / 9 - 1 / 2 = -(dv / 9) by ring, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9)]; linarith
    have hw1_bd : 3 / 8 < |w 1| ∧ |w 1| < 5 / 8 := by
      dsimp only [w]; cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
      · rw [abs_of_neg (by linarith [(abs_le.mp hdv_bd).2])]; exact ⟨by linarith [(abs_le.mp hdv_bd).2], by linarith [(abs_le.mp hdv_bd).1]⟩
      · rw [abs_of_pos (by linarith [(abs_le.mp hdv_bd).2])]; exact ⟨by linarith [(abs_le.mp hdv_bd).2], by linarith [(abs_le.mp hdv_bd).1]⟩
    have hw0_bd : |w 0| ≤ 1 / 1024 := by dsimp only [w]; cases b' <;> simpa using hs1_1024
    have hwU : w ∈ swFinalGroupA4Usub := ⟨hw0_bd.trans_lt (by norm_num), hw1_bd.2.trans (by norm_num), by rw [hsnd_eq]; linarith⟩
    refine ⟨w, hwU, hfe.trans (B1.hΦch_eq sl.2 w hwU (Or.inr (Or.inl hw1_bd.1.le))), hw0_bd, hw1_off,
      hw1_bd.1, hw1_bd.2, by rw [hsnd_eq]; linarith, by rw [hsnd_eq]; linarith, fun heq => by
        rw [hsnd_eq, hdu_refl, hdu, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk0.le), heq]
        dsimp only [ε_p, δ, swFinalGroupA3_eps, swFinalGroupA3_germRadius]; field_simp [hk0.ne']; ring⟩
  · intro x i u' hE hlt p; have hk0 := (B1.hk_bd x i).1
    let u_raw : Euc 2 := (k_exp x i)⁻¹ • (u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1)
    let u_loc : Euc 2 := swA0B5BRefl2CLM (τ_u p) u_raw
    have hraw_lt : ‖u_raw‖ < 3 / 80 := by
      dsimp only [u_raw]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk0.le), inv_mul_lt_iff₀ hk0]; linarith
    have hu_lt : ‖u_loc‖ < 3 / 80 := by simpa only [u_loc, swA0B5BRefl2CLM_norm] using hraw_lt
    have hrep : u'.1 = (swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_raw := by
      dsimp only [u_raw]; rw [smul_inv_smul₀ hk0.ne', add_sub_cancel]
    have hcore_eq : (D_cap x).disc.core u' = Φ_push p (Φ_ch p (WithLp.toLp 2 ![0, swFinalGroupA4CenterZ1 Sel p + u_loc 0, 5 / 4, u_loc 1])) := by
      change (D_cap x).disc.framing (u', ⟨0, mem_closedBall_self zero_le_one⟩) = _
      rw [← (D_cap x).disc.extMap_eq]; change (D_cap x).disc.extMap (euc2ProdToEuc4 (u'.1, 0)) = _
      rw [hrep, hGerm x i u_raw ⟨0, mem_closedBall_self zero_le_one⟩ hraw_lt]
      congr 2; ext k; fin_cases k <;> simp [u_loc, p, pOf, swA0B5BRefl2CLM_apply0, swA0B5BRefl2CLM_apply1]
    by_cases h64 : ‖u_loc‖ ≤ 1 / 64
    · have hFl (b : Bool) : (17 / 16 : ℝ) * (1 / 4096) ≤ ‖u_loc - swFinalGroupA3_flankOffset b‖ ∧
          ((∀ j, (1 + ε_p x j) * δ x j ≤ ‖u'.1 - u x j‖) → (17 / 16 : ℝ) * (1 / 4096) < ‖u_loc - swFinalGroupA3_flankOffset b‖) := by
        let b' : Bool := xor b (τ_u p)
        let j : Fin (swFinalGroupF_g Sel x) := if b' then ⟨i.1, by dsimp only [swFinalGroupF_g]; omega⟩
          else ⟨i.1 + swFinalGroupF_n Sel x, by dsimp only [swFinalGroupF_g]; omega⟩
        have hpj : swFinalGroupF_parent Sel x j = i := by
          cases hb' : b'
          · dsimp [j, swFinalGroupF_parent]; rw [hb']; simp only [Bool.false_eq_true, ↓reduceIte]
            have hnot : ¬(i.1 + swFinalGroupF_n Sel x < swFinalGroupF_n Sel x) := by omega
            simp [hnot]
          · dsimp [j, swFinalGroupF_parent]; rw [hb']; simp [i.2]
        have hbj : swFinalGroupF_isPos Sel x j = b' := by
          cases hb' : b'
          · dsimp [j, swFinalGroupF_isPos]; rw [hb']; simp only [Bool.false_eq_true, ↓reduceIte]; simp [show ¬(i.1 + swFinalGroupF_n Sel x < swFinalGroupF_n Sel x) by omega]
          · dsimp [j, swFinalGroupF_isPos]; rw [hb']; simp [i.2]
        have hdiff_raw : u_raw - swFinalGroupA3_flankOffset b' = (k_exp x i)⁻¹ • (u'.1 - u x j) := by
          simp only [u_raw, u, swFinalGroupA3_germCenter, hpj, hbj, sub_add_eq_sub_sub, smul_sub, inv_smul_smul₀ hk0.ne']
        have hnorm_r : ‖u_loc - swFinalGroupA3_flankOffset b‖ = ‖u_raw - swFinalGroupA3_flankOffset b'‖ := by
          have hfl' : swA0B5BRefl2CLM (τ_u p) (swFinalGroupA3_flankOffset b') = swFinalGroupA3_flankOffset b := by
            rw [hFlankRefl p b']; dsimp only [b']; cases τ_u p <;> cases b <;> rfl
          rw [← hfl', show u_loc - swA0B5BRefl2CLM (τ_u p) (swFinalGroupA3_flankOffset b') =
            swA0B5BRefl2CLM (τ_u p) (u_raw - swFinalGroupA3_flankOffset b') by rw [map_sub], swA0B5BRefl2CLM_norm]
        refine ⟨?_, fun hfar => ?_⟩
        · rw [hnorm_r, hdiff_raw, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk0.le), le_inv_mul_iff₀ hk0]
          have := hE j; dsimp only [δ, swFinalGroupA3_germRadius] at this; rw [hpj] at this; linarith
        · rw [hnorm_r, hdiff_raw, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk0.le), lt_inv_mul_iff₀ hk0]
          have := hfar j; dsimp only [ε_p, δ, swFinalGroupA3_eps, swFinalGroupA3_germRadius] at this; rw [hpj] at this; nlinarith
      obtain ⟨w, hwU, hwE, hw0, hw17s, hw17, hwSig, _⟩ := hPush_kept p 0 u_loc (by norm_num) h64
        (by simpa [swFinalGroupA3_flankOffset] using (hFl true).1) (by simpa [swFinalGroupA3_flankOffset] using (hFl false).1)
      rcases hPush_maps p ⟨_, a0b5f_mem_Bpush_of_u64 (hc1_38 p) h64, rfl⟩ with ⟨w', hw'B, hw'E⟩
      have hww' : w' = w := B1.hΦch_inj p (s1bp_Kpush_sub_Usub ⟨hw'B.1.le, hw'B.2.1.le, hw'B.2.2.1.le, hw'B.2.2.2.le⟩) hwU (hw'E.trans hwE)
      subst hww'
      refine ⟨w', hwU, hcore_eq.trans hwE, hw0, hw17, fun hfar => hw17s (by simpa [swFinalGroupA3_flankOffset] using (hFl true).2 hfar)
        (by simpa [swFinalGroupA3_flankOffset] using (hFl false).2 hfar), fun hmem => ?_⟩
      have hsig := B1.hΦch_sig17 p w' hwU hw'B.1.le hw'B.2.1.le (by linarith [hw'B.2.2.1]) hw17 hmem
      exact hwSig ⟨hsig.1, hsig.2.1, by linarith [hsig.2.2]⟩
    · push Not at h64
      let w0 : Euc4 := WithLp.toLp 2 ![0, swFinalGroupA4CenterZ1 Sel p + u_loc 0, 5 / 4, u_loc 1]
      have hu0 : |u_loc 0| < 3 / 80 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u_loc 0).trans_lt hu_lt
      have hu1 : |u_loc 1| < 3 / 80 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u_loc 1).trans_lt hu_lt
      have hw0U : w0 ∈ swFinalGroupA4Usub := by
        refine ⟨by simp [w0], (abs_add_le _ _).trans_lt (by linarith [hc1_38 p]), ?_⟩
        have hsq := s1bp_snd_norm_sq w0; change ‖euc4SndCLM w0‖ ^ 2 = (5 / 4 : ℝ) ^ 2 + (u_loc 1) ^ 2 at hsq
        have h1s : (u_loc 1) ^ 2 ≤ (3 / 80 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (u_loc 1)]
        nlinarith [norm_nonneg (euc4SndCLM w0)]
      have hsnd : 17 / 16 < ‖euc4SndCLM w0‖ := lt_of_lt_of_le (by norm_num : (17 / 16 : ℝ) < 5 / 4) (swA0B5F_snd_ge_z2 w0)
      refine ⟨w0, hw0U, hcore_eq.trans (hPush_idHi p 0 (5 / 4) u_loc (by norm_num) h64.le hw0U), rfl, hsnd.le, fun _ => hsnd, fun hmem => ?_⟩
      have hsig := B1.hΦch_sig17 p w0 hw0U (by simp [w0]) ((abs_add_le _ _).trans (by linarith [hc1_38 p])) (by simp [w0]; norm_num) hsnd.le hmem
      have hu00 : u_loc 0 = 0 := by have := hsig.1; simp [w0] at this; linarith
      have hu10 : u_loc 1 = 0 := by simpa [w0] using hsig.2.1
      have hzn : ‖u_loc‖ = 0 := by rw [norm_eq_zero]; ext k; fin_cases k <;> simp [hu00, hu10]
      linarith

end Stage2CorePushHelpers

#print axioms Poincare4DModern.Core.swFinalGroupA0B5F_stage2_corePush_and_helpers

end Poincare4DModern.Core
