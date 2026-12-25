/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Batteries.Tactic.OpenPrivate
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step0QvClamp4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step0EnvB_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# `CLAUDE-CMD-43` Step 0C: Complete 17-Field `SwFinal99BStep0Env` & Tightened `K_out_slot` Closer
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step0Uncond4D`)

Slice 3 (`≤ 20 KB`) of Step 0: proves `Poincare4DModern.Core.swFinal99B_step0_env_of_coreGraph`,
discharging ALL 17 fields of `15:15`-revised `SwFinal_99B.SwFinal99BStep0Env` (including `hKslot_pw`
and `hCyl_clear`) PLUS the tightened `15:45`-window `#569`/`#577`/`#591` clauses:
- `K_out_slot i = swFinal99BLowSlot ... i ∪ closure (swFinal99BDonThin R d_thin i \ rCyl_e l) ∪ swFinal99BDonRim R r_exp i ∪ TD R i`,
- `Disjoint (closure (swFinal99BDonThin R d_thin i \ rCyl_e l)) (S1.B.swarmRetainedBase S1.ρ l)`.
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

open private swOutEnv_isCompact_eucBox swOutEnv_scale_torusChordMap
  from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_OutEnv_StaticPoleBoxEnvelope4D

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Step0Uncond

local notation "e2p" => euc4ToEuc2Prod
local notation "p2e" => euc2ProdToEuc4
local notation "pB" => cdxAstra25_partnerBase
local notation "rCyl" => swFinalOutEnv_retCyl
local notation "TD" => swFinalThinDonor
local notation "own" => swFinalGroupF_owner
local notation "Nbr" => swFinalRoom01_N_br

/-- **Complete 17-Field `SwFinal99BStep0Env` + Tightened `K_out_slot` Builder**:
Discharges ALL 17 fields of `15:15`-revised `SwFinal_99B.SwFinal99BStep0Env` PLUS the exact
`#569`/`#577`/`#591` `K_out_slot` closure equality and `Disjoint (closure (DonThin \ rCyl)) retainedBase`. -/
theorem swFinal99B_step0_env_of_coreGraph
    (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {r_res ρ_user cut_extra α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ}
    {b_q b_w_base : Qv.Q.S.κ → Bool} {x₀ : Qv.Q.S.κ → ClosedD2} {δ₀ ρ_graph : Qv.Q.S.κ → ℝ}
    {a_k : Qv.Q.S.κ → Euc 2 → Euc 2} {φ_cut : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2}
    (hQv : SwFinal99BQvGraphClamp (hLift := hLift) r_res ρ_user cut_extra α_cut r_pole R_col r_unell
      δ_W δ_far c_z L_φ L_αv b_q b_w_base x₀ δ₀ ρ_graph a_k φ_cut)
    (hCG : SwFinal99BStep0CoreGraph (Qv := Qv) r_res cut_extra α_cut δ_W δ_far x₀ a_k φ_cut)
    {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq)) (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA : SwFinal99BThinCap R false} {CB : SwFinal99BThinCap R true} {b_clif : Qv.Q.S.κ → ℝ}
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA CB b_clif) :
    ∃ r_u εp Φ dt re ρc Ks Ke Z,
      SwFinal99BStep0Env R CA CB r_res r_unell δ_far b_clif x₀ δ₀ ρ_graph a_k φ_cut r_u εp Φ dt re ρc Ks Ke Z := by
  classical
  let J_don := Bool × S2BPuncIdx Sel
  let AllCores : Set M := ⋃ y, range (G.C y).disc.core
  let AllTori : Set M := ⋃ k : Qv.Q.S.κ, ⋃ j : Fin (S1.C k).g, (S1.t k).torusMap j '' modelPuncturedTorus4D
  let r_u : Qv.Q.S.κ → ℝ := fun l => 2 * δ₀ l
  have hP := hQv.hP; have hδ₀0 (l : Qv.Q.S.κ) : 0 < δ₀ l := (hQv.hS2B l).2.1
  have hδfar_δ₀ (l : Qv.Q.S.κ) : δ_far l ≤ δ₀ l := (hQv.hClamp l).1
  obtain ⟨r_exp, ε_post, W_ret, hHdon_cont, hTD_p, hRim_p, hε_p, hWret_pw, hRet_p, hCyl_cl⟩ :=
    sw99BS0_retAndRim_setup hEx hQv hGood
  have hε0 (l : Qv.Q.S.κ) : 0 < ε_post l := (hε_p l).1
  have hε12 (l : Qv.Q.S.κ) : ε_post l < 1 / 2 := (hε_p l).2
  let rCyl_e (l : Qv.Q.S.κ) : Set M := rCyl Qv l (x₀ l) (r_u l) ((1 + ε_post l) * (S1.ρ l).1)
  have hRmid_le (l : Qv.Q.S.κ) : (1 + ε_post l) * (S1.ρ l).1 ≤ (3 / 2 : ℝ) * ρ_user l := by
    nlinarith [hε12 l, (S1.ρ l).2.1, hGood.h04A.hρ l]
  let Φ_l : Qv.Q.S.κ → SmoothEucDiffeo 4 := fun l => sw99BS0_mkShear (x₀ l) (a_k l) (hQv.hS2B l).2.2.2.2.2.2.1
  let V_op (l : Qv.Q.S.κ) : Set Euc4 :=
    ball (p2e ((x₀ l).1, 0)) (δ_far l) ∩ {w : Euc4 | ‖(e2p w).1 - (x₀ l).1‖ < r_u l ∧ ‖(e2p w).2‖ < (1 + ε_post l) * (S1.ρ l).1}
  obtain ⟨ρ_cap, d_thin, hVop_open, hSlot_p, hLow_ball, hLow_sub_rCyl, hLow_cpt, hρ_gap, hd_missTop, hd_missSout⟩ :=
    sw99BS0_lowSlot_and_dThin_setup hQv hCG hGood hHdon_cont hε_p
  have hInjW (l : Qv.Q.S.κ) : InjOn (Qv.Q.S.whitney l).extMap (ball (p2e ((x₀ l).1, 0)) (δ_W l)) :=
    (hQv.hClamp l).2.2.2.2.1
  have hOff_lt (i : J_don) : (R i.1).num.offset i.2 < α_cut (pB Sel i.2) :=
    (hGood.h04A.hCut i).trans_lt (hP.hcut_lt_αcut _)
  have hLow_pw : Pairwise (Disjoint on fun i : J_don => swFinal99BLowSlot R ε_post φ_cut Φ_l ρ_cap i) := by
    intro i j hij
    dsimp only [Function.onFun]
    by_cases hl : pB Sel i.2 = pB Sel j.2
    · let l := pB Sel i.2
      rw [disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
      have h1b : (Φ_l l).toEquiv z₁ ∈ ball (p2e ((x₀ l).1, 0)) (δ_W l) :=
        Metric.ball_subset_ball (by linarith [hP.hδfar_pos l, hP.hδfar_le l]) (hLow_ball i z₁ hz₁.1 hz₁.2).1
      have h2b' : (Φ_l l).toEquiv z₂ ∈ ball (p2e ((x₀ l).1, 0)) ((3 / 4 : ℝ) * δ_far l) := by
        simpa [← hl] using (hLow_ball j z₂ hz₂.1 hz₂.2).1
      have h2b : (Φ_l l).toEquiv z₂ ∈ ball (p2e ((x₀ l).1, 0)) (δ_W l) :=
        Metric.ball_subset_ball (by linarith [hP.hδfar_pos l, hP.hδfar_le l]) h2b'
      have hz_eq : z₁ = z₂ := (Φ_l l).toEquiv.injective (hInjW l h1b h2b (by simpa [← hl] using hEq.symm))
      subst hz_eq
      have hpw := swFinal_groupC_lowPoleZone_pairwiseDisjoint_of_lip
        (I := {k : J_don // pB Sel k.2 = l}) (z_p := fun k => (swFinal03_z_p R k.1).1)
        (α := fun k => (R k.1.1).num.offset k.1.2) (φ := fun α v => φ_cut l α v)
        (σ := swP1MidJ_02D1_shearBump ((1 + ε_post l / 2) * (S1.ρ l).1) ((1 + ε_post l) * (S1.ρ l).1))
        (c_z := c_z l) (L_αv := L_αv l) (R_mid := (1 + ε_post l) * (S1.ρ l).1) (ρ_w := fun k => ρ_cap k.1)
        (fun a b hab => by
          by_contra hne; exact (swFinal03_sameBase_offset_and_pole_ne hGood (fun h => hne (Subtype.ext h))
            (a.2.trans b.2.symm)).2.2 hab)
        (hP.hcz_pos l) (hP.hLαv_pos l).le (by linarith [hRmid_le l, hP.hρ_le_quarter l])
        (fun a b => by
          have hba : pB Sel b.1.2 = pB Sel a.1.2 := b.2.trans a.2.symm
          have hsep := hQv.hcz_sep (pB Sel a.1.2) _ _ ((R a.1.1).num.offset_pos a.1.2) (hOff_lt a.1)
            ((R b.1.1).num.offset_pos b.1.2) (hba ▸ hOff_lt b.1) ((R a.1.1).num.offset_bd a.1.2)
            ((R b.1.1).num.offset_bd b.1.2) ((R a.1.1).num.width_pos a.1.2) ((R a.1.1).num.width_bd a.1.2)
            ((R b.1.1).num.width_pos b.1.2) ((R b.1.1).num.width_bd b.1.2)
            ((R a.1.1).torus a.1.2) (hba ▸ (R b.1.1).torus b.1.2)
            (swFinal03_z_p R a.1) (swFinal03_z_p R b.1)
            (swFinal03_z_p_props R a.1).2.2.2.1
            (Eq.rec (motive := fun l' (h : pB Sel b.1.2 = l') =>
              (Qv.Q.S.whitney l').core (swFinal03_z_p R b.1) = (h ▸ (R b.1.1).torus b.1.2).torusMap (torusChordMap 0))
              (swFinal03_z_p_props R b.1).2.2.2.1 hba)
          rwa [a.2] at hsep)
        (fun a b v hv =>
          (hQv.hClamp l).2.2.2.2.2.2 _
            (by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ((R a.1.1).num.offset_pos a.1.2)]; have h := hOff_lt a.1; rwa [a.2] at h)
            _ (by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ((R b.1.1).num.offset_pos b.1.2)]; have h := hOff_lt b.1; rwa [b.2] at h)
            v (mem_closedBall_zero_iff.mpr hv))
        (fun t => swP1MidJ_02D1_shearBump_mem_Icc _ _ t)
        (by have := hP.hcz_bd l; nlinarith [hP.hLαv_pos l, hRmid_le l])
        (fun a b hab => by
          have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
          have hαpos : 0 < |(R a.1.1).num.offset a.1.2 - (R b.1.1).num.offset b.1.2| :=
            abs_pos.mpr (sub_ne_zero.mpr (swFinal03_sameBase_offset_and_pole_ne hGood hne (a.2.trans b.2.symm)).2.2)
          have hpa := hρ_gap a.1 b.1 hne (a.2.trans b.2.symm); rw [a.2] at hpa
          have hpb := hρ_gap b.1 a.1 hne.symm (b.2.trans a.2.symm); rw [b.2, abs_sub_comm] at hpb
          nlinarith [hP.hcz_pos l])
      exact disjoint_left.mp (hpw (show (⟨i, rfl⟩ : {k : J_don // pB Sel k.2 = l}) ≠ ⟨j, hl.symm⟩ from
        fun h => hij (congrArg Subtype.val h))) hz₁ (by rw [← hl] at hz₂; exact hz₂)
    · exact (hWret_pw hl).mono ((hLow_sub_rCyl i).trans (hRet_p _).1) ((hLow_sub_rCyl j).trans (hRet_p _).1)
  have hd0 (i : J_don) : 0 < d_thin i := (hSlot_p i).1
  have hd_le (i : J_don) : d_thin i ≤ 1 / 2 := (hSlot_p i).2.1
  have hd_clif (i : J_don) : d_thin i < b_clif (pB Sel i.2) := (hSlot_p i).2.2.1
  have hKthin_cpt (i : J_don) : IsCompact (swFinal99BDonThin R d_thin i) :=
    ((by simpa using swOutEnv_isCompact_eucBox 0 (1 / 4) (d_thin i) :
      IsCompact {w : Euc4 | ‖(e2p w).1‖ ≤ 1 / 4 ∧ ‖(e2p w).2‖ ≤ d_thin i}).image_of_continuousOn
      ((hHdon_cont i).mono fun _ hw => ⟨hw.1, hw.2.trans ((hd_le i).trans (by norm_num))⟩))
  have hKthin_sub_punc (i : J_don) : swFinal99BDonThin R d_thin i ⊆ sub24_08F2_donorPuncBox ((R i.1).torus i.2) := by
    have hSub := sub24_08F2_thinChordBox_subset_donorPuncBox ((R i.1).torus i.2) (d := 1 / 2) (by norm_num) (by norm_num)
    rintro _ ⟨w, ⟨hq, hv⟩, rfl⟩; exact hSub ⟨w, ⟨hq, hv.trans ((hd_le i).trans (by norm_num))⟩, rfl⟩
  let K_out_slot (i : J_don) : Set M :=
    swFinal99BLowSlot R ε_post φ_cut Φ_l ρ_cap i ∪
      closure (swFinal99BDonThin R d_thin i \ rCyl_e (pB Sel i.2)) ∪
      swFinal99BDonRim R r_exp i ∪ TD R i
  let K_out_env (i : J_don) : Set M :=
    rCyl_e (pB Sel i.2) ∪ swFinal99BDonThin R d_thin i ∪ swFinal99BDonRim R r_exp i ∪ TD R i
  let Z_out_env : Set M := ⋃ i : J_don, K_out_env i
  have hKenv_cpt (i : J_don) : IsCompact (K_out_env i) :=
    (((swFinalOutEnv_retCyl_isCompact Qv _ (x₀ _) (r_u _) _).union (hKthin_cpt i)).union (hRim_p i).2.2.1).union (hTD_p i).1
  have hKenv_N (i : J_don) : K_out_env i ⊆ Nbr Sel R (own Sel i) := by
    have hPunc_N : sub24_08F2_donorPuncBox ((R i.1).torus i.2) ⊆ Nbr Sel R (own Sel i) :=
      ((swFinalC1_puncBox_sub_cornerOpenBall_and_clears hEx.toFull hGood.h04A hGood.hTop_clear_puncBox).2.2.2.2.2.1 i).trans
        (((Qv.Q.cornerChart (pB Sel i.2)).chart.imgOpenBall_subset_imgBall).trans (swFinalRoom01_cornerBall_sub_ownerN_br Sel R i))
    have hTD_N : TD R i ⊆ Nbr Sel R (own Sel i) := by
      obtain ⟨⟨x, j⟩, hEq⟩ := (swFinalGroupF_slot_bijective Sel).2 i
      rcases hEq with rfl; rw [swFinalGroupF_owner_slot]; exact (swFinalRoom01_N_br_props Sel R).2.2.1 x j
    exact union_subset (union_subset (union_subset ((hRet_p _).2.2.2.2.2.2.2 i rfl)
      ((hKthin_sub_punc i).trans hPunc_N)) ((hRim_p i).2.2.2.2.trans hPunc_N)) hTD_N
  have hKenv_lf : LocallyFinite K_out_env := (swFinalRoom01_ownerN_br_lf Sel R).subset hKenv_N
  have hKthin_tori (i : J_don) : Disjoint (swFinal99BDonThin R d_thin i) AllTori := by
    have hsub : swFinal99BDonThin R d_thin i ⊆
        ((R i.1).torus i.2).torusMap '' (torusNormalScale (d_thin i / 2) '' swarmFullThickTorus4D) := by
      rintro _ ⟨w, ⟨hq, hv⟩, rfl⟩
      let w' : Euc4 := p2e ((e2p w).1, (d_thin i)⁻¹ • (e2p w).2)
      have hv' : ‖(e2p w').2‖ ≤ 1 := by
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hd0 i).le)]
        exact (mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr (hd0 i).le)).trans (by rw [inv_mul_cancel₀ (hd0 i).ne'])
      have hmem : torusChordMap w' ∈ swarmFullThickTorus4D := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod w']
        exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D
          (by change ‖(e2p w').1‖ ≤ 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith) hv'
      refine ⟨torusNormalScale (d_thin i / 2) (torusChordMap w'), ⟨torusChordMap w', hmem, rfl⟩, ?_⟩
      change ((R i.1).torus i.2).torusMap (torusNormalScale (d_thin i / 2) (torusChordMap w')) =
        ((R i.1).torus i.2).torusMap (torusNormalScale (1 / 2) (torusChordMap w))
      rw [swOutEnv_scale_torusChordMap (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith) hv',
        swOutEnv_scale_torusChordMap (hq.trans (by norm_num)) (hv.trans ((hd_le i).trans (by norm_num)))]
      congr 2; refine congrArg p2e (Prod.ext (by simp [w', euc4ToEuc2Prod_euc2ProdToEuc4]) ?_)
      simp only [w', euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
      rw [show d_thin i / 2 * (d_thin i)⁻¹ = 1 / 2 by field_simp [(hd0 i).ne']]
    exact (hGood.hThinFull_clear_s1NoBase i (half_pos (hd0 i)).le (by linarith [hd_clif i, hd0 i])
      (by linarith [hd_le i])).mono hsub (subset_union_left.trans subset_union_left)
  have hZ_tori (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) :
      Disjoint Z_out_env ((S1.t k).torusMap j '' modelPuncturedTorus4D) :=
    (disjoint_iUnion_left.mpr fun i =>
      ((((hRet_p _).2.2.1.union_left (hKthin_tori i)).union_left (hRim_p i).2.2.2.1).union_left (hTD_p i).2)).mono_right
      fun _ hy => mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨j, hy⟩⟩
  have hRest_disj_Low (i j : J_don) (hij : i ≠ j) :
      Disjoint (closure (swFinal99BDonThin R d_thin i \ rCyl_e (pB Sel i.2)) ∪
        swFinal99BDonRim R r_exp i ∪ TD R i) (swFinal99BLowSlot R ε_post φ_cut Φ_l ρ_cap j) := by
    by_cases hl : pB Sel i.2 = pB Sel j.2
    · refine ((disjoint_left.mpr fun y hyC hyL => ?_).union_left
        ((hRet_p _).2.2.2.2.2.1 i |>.symm.mono_right (hLow_sub_rCyl j))).union_left
        ((hRet_p _).2.2.2.2.1 i |>.symm.mono_right (hLow_sub_rCyl j))
      let l := pB Sel j.2
      have hyT : y ∈ swFinal99BDonThin R d_thin i := closure_minimal sdiff_subset (hKthin_cpt i).isClosed hyC
      rcases hyL with ⟨z, hz, rfl⟩
      obtain ⟨hzW_b, hdu, hdv⟩ := hLow_ball j z hz.1 hz.2
      let zW := (Φ_l l).toEquiv z
      rcases lt_or_eq_of_le hdv with hlt | heq
      · have hzW_V : zW ∈ V_op l := ⟨Metric.ball_subset_ball (by linarith [hP.hδfar_pos l]) hzW_b,
          by linarith [hdu, hδfar_δ₀ l, hδ₀0 l], hlt⟩
        obtain ⟨_, ⟨w, hw, rfl⟩, hy'D⟩ := mem_closure_iff.mp hyC _ (hVop_open l) ⟨zW, hzW_V, rfl⟩
        exact hy'D.2 (hl.symm ▸ ⟨w, ⟨hw.2.1.le, hw.2.2.le⟩, rfl⟩)
      · have hsb : swP1MidJ_02D1_shearBump ((1 + ε_post l / 2) * (S1.ρ l).1) ((1 + ε_post l) * (S1.ρ l).1) ‖(e2p z).2‖ = 1 := by
          have hv_eq : (e2p zW).2 = (e2p z).2 := by
            change (e2p (p2e (euc4FstCLM z + (a_k l (euc4SndCLM z) - (x₀ l).1), euc4SndCLM z))).2 = _
            rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
          rw [← hv_eq, heq]
          exact sw99BS0_shearBump_top (mul_pos (by linarith [hε0 l]) (S1.ρ l).2.1) (by nlinarith [hε0 l, (S1.ρ l).2.1])
        have htop : (Qv.Q.S.whitney l).extMap zW ∈
            (Qv.Q.S.whitney l).extMap '' {w : Euc4 | w ∈ closedBall (p2e ((x₀ l).1, 0)) ((3 / 4 : ℝ) * δ_far l) ∧
              ‖(e2p w).2‖ = (1 + ε_post l) * (S1.ρ l).1 ∧
              ‖(e2p w).1 - ((swFinal03_z_p R j).1 + φ_cut l ((R j.1).num.offset j.2) (e2p w).2 +
                (a_k l (e2p w).2 - (x₀ l).1))‖ ≤ 2 * ρ_cap j} := by
          refine ⟨zW, ⟨Metric.ball_subset_closedBall hzW_b, heq, ?_⟩, rfl⟩
          have hzW1 : (e2p zW).1 = (e2p z).1 + (a_k l (e2p z).2 - (x₀ l).1) := by
            change (e2p (p2e (euc4FstCLM z + (a_k l (euc4SndCLM z) - (x₀ l).1), euc4SndCLM z))).1 = _
            rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
          have hzW2 : (e2p zW).2 = (e2p z).2 := by
            change (e2p (p2e (euc4FstCLM z + (a_k l (euc4SndCLM z) - (x₀ l).1), euc4SndCLM z))).2 = _
            rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
          have h2 := hz.2; rw [hsb, one_smul] at h2
          have hid : (e2p zW).1 - ((swFinal03_z_p R j).1 + φ_cut l ((R j.1).num.offset j.2) (e2p zW).2 +
              (a_k l (e2p zW).2 - (x₀ l).1)) =
              (e2p z).1 - ((swFinal03_z_p R j).1 + φ_cut l ((R j.1).num.offset j.2) (e2p z).2) := by
            rw [hzW1, hzW2]; abel
          rw [hid]; exact h2
        exact disjoint_left.mp (hd_missTop i j hij.symm hl.symm) hyT htop
    · refine ((hRet_p _).2.2.2.2.2.2.1 i hl).symm.mono (union_subset (union_subset
        ((closure_minimal sdiff_subset (hKthin_cpt i).isClosed).trans ((hKthin_sub_punc i).trans (sub24_08F2_donorPuncBox_subset_full _)))
        ((hRim_p i).2.2.2.2.trans (sub24_08F2_donorPuncBox_subset_full _))) (swFinalRoom01_thinDonor_sub_full R i))
        (hLow_sub_rCyl j)
  refine ⟨r_u, ε_post, Φ_l, d_thin, r_exp, ρ_cap, K_out_slot, K_out_env, Z_out_env,
    { hClosed := hKenv_lf.isClosed_iUnion fun i => (hKenv_cpt i).isClosed
      hAllCores := disjoint_iUnion_left.mpr fun i => by
        have hF : Disjoint (swFinalE1FullDonor R i) AllCores := (hGood.h04A.hDon i).2.2.2.2.2.2.1
        exact ((((hRet_p _).2.1.union_left (hF.mono_left ((hKthin_sub_punc i).trans (sub24_08F2_donorPuncBox_subset_full _)))).union_left
          (hF.mono_left ((hRim_p i).2.2.2.2.trans (sub24_08F2_donorPuncBox_subset_full _)))).union_left
          (hF.mono_left (swFinalRoom01_thinDonor_sub_full R i)))
      hParBdry := fun y => disjoint_right.mpr fun _ ⟨q, hq⟩ hy => by
        subst hq
        rcases y with ⟨k, ⟨j | j, _⟩⟩
        · exact disjoint_left.mp (hZ_tori k (j.cast (sep.hG_eq k))) hy ⟨torusBasisAMap q, (torusBasis_mem_and_not_bdry.1 q).1, rfl⟩
        · exact disjoint_left.mp (hZ_tori k (j.cast (sep.hG_eq k))) hy ⟨torusBasisBMap q, (torusBasis_mem_and_not_bdry.2 q).1, rfl⟩
      hStage1Tori := hZ_tori
      hK_sub_Z := fun i => subset_iUnion K_out_env i
      hKslot_cpt := fun i => (((hLow_cpt i).union
        ((hKthin_cpt i).of_isClosed_subset isClosed_closure (closure_minimal sdiff_subset (hKthin_cpt i).isClosed))).union
        (hRim_p i).2.2.1).union (hTD_p i).1
      hKslot_sub_Kenv := fun i =>
        union_subset (union_subset (union_subset
          ((hLow_sub_rCyl i).trans ((subset_union_left.trans subset_union_left).trans subset_union_left))
          ((closure_minimal sdiff_subset (hKthin_cpt i).isClosed).trans ((subset_union_right.trans subset_union_left).trans subset_union_left)))
          (subset_union_right.trans subset_union_left)) subset_union_right
      hKslot_pw := fun i j hij => by
        have hSub (k : J_don) : closure (swFinal99BDonThin R d_thin k \ rCyl_e (pB Sel k.2)) ∪
            swFinal99BDonRim R r_exp k ∪ TD R k ⊆ swFinalE1FullDonor R k :=
          union_subset (union_subset
            ((closure_minimal sdiff_subset (hKthin_cpt k).isClosed).trans
              ((hKthin_sub_punc k).trans (sub24_08F2_donorPuncBox_subset_full _)))
            ((hRim_p k).2.2.2.2.trans (sub24_08F2_donorPuncBox_subset_full _)))
            (swFinalRoom01_thinDonor_sub_full R k)
        have hEq (k : J_don) : K_out_slot k = swFinal99BLowSlot R ε_post φ_cut Φ_l ρ_cap k ∪
            (closure (swFinal99BDonThin R d_thin k \ rCyl_e (pB Sel k.2)) ∪ swFinal99BDonRim R r_exp k ∪ TD R k) := by
          dsimp only [K_out_slot]; simp only [union_assoc]
        dsimp only [Function.onFun]; rw [hEq i, hEq j]
        exact ((hLow_pw hij).union_right (hRest_disj_Low j i hij.symm).symm).union_left
          ((hRest_disj_Low i j hij).union_right ((hGood.h04A.hR_pw hij).mono (hSub i) (hSub j)))
      hKslot_eq := fun _ => rfl
      hDonThin_disj_retBase := fun i => disjoint_left.mpr fun y hyC hyRet => by
        let l := pB Sel i.2
        have hyT : y ∈ swFinal99BDonThin R d_thin i := closure_minimal sdiff_subset (hKthin_cpt i).isClosed hyC
        by_cases hyV : y ∈ (Qv.Q.S.whitney l).extMap '' V_op l
        · obtain ⟨_, ⟨w, hw, rfl⟩, hy'D⟩ := mem_closure_iff.mp hyC _ (hVop_open l) hyV
          exact hy'D.2 ⟨w, ⟨hw.2.1.le, hw.2.2.le⟩, rfl⟩
        · exact disjoint_left.mp (hd_missSout i) hyT ⟨hyRet, hyV⟩
      hKenv_eq := fun _ => rfl
      hKenv_cpt := hKenv_cpt
      hKenv_lf := hKenv_lf
      hKenv_N := hKenv_N
      hRet_top := fun _ => (hRet_p _).2.2.2.1
      hCornerParams := fun l =>
        ⟨(hQv.hS2B l).1, hδ₀0 l, (hQv.hS2B l).2.2.1, (hQv.hS2B l).2.2.2.1, rfl, hε0 l, hε12 l,
         by linarith [hRmid_le l, (hQv.hClamp l).2.2.1], by dsimp only [r_u]; linarith [hδfar_δ₀ l, hδ₀0 l],
         (hQv.hS2B l).2.2.2.2.2.2.1, (hQv.hS2B l).2.2.2.2.2.2.2.1,
         fun v hv => le_min ((hQv.hS2B l).2.2.2.2.2.2.2.2.1 v) ((hQv.hClamp l).2.2.2.1 v (hv.trans (hRmid_le l))),
         (hQv.hS2B l).2.2.2.2.2.2.2.2.2,
         fun z => by change (e2p (p2e (_, euc4SndCLM z))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4],
         fun u v _ _ => by
           change p2e (euc4FstCLM (p2e (u, v)) + (a_k l (euc4SndCLM (p2e (u, v))) - (x₀ l).1), euc4SndCLM (p2e (u, v))) = _
           have h1 : euc4FstCLM (p2e (u, v)) = u := by change (e2p (p2e (u, v))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
           have h2 : euc4SndCLM (p2e (u, v)) = v := by change (e2p (p2e (u, v))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
           rw [h1, h2]⟩
      hSlotParams := fun i =>
        ⟨hd0 i, hd_le i, by linarith [hd_clif i, hd0 i], (hRim_p i).1, (hRim_p i).2.1,
         (hSlot_p i).2.2.2.1, (hSlot_p i).2.2.2.2.1, (hSlot_p i).2.2.2.2.2.1, (hSlot_p i).2.2.2.2.2.2⟩
      hCyl_clear := hCyl_cl }⟩

/-- **Unconditional Step 0 Closer (`Poincare4DModern.Core.swFinal99B_step0_uncond`)**:
Zero external hypotheses (no `hCG`, no `_of_…`), matching final `SwFinal_99B.hStep0` verbatim. -/
theorem swFinal99B_step0_uncond :
    ∀ (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P) (hLift : SwarmCliffordModelLiftEq_v5 Qv),
      Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
      ∃ (r_res ρ_user cut_extra α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ)
        (b_q b_w_base : Qv.Q.S.κ → Bool) (x₀ : Qv.Q.S.κ → ClosedD2) (δ₀ ρ_graph : Qv.Q.S.κ → ℝ)
        (a_k : Qv.Q.S.κ → Euc 2 → Euc 2) (φ_cut : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2),
        SwFinal99BQvGraphClamp (hLift := hLift) r_res ρ_user cut_extra α_cut r_pole R_col r_unell
          δ_W δ_far c_z L_φ L_αv b_q b_w_base x₀ δ₀ ρ_graph a_k φ_cut ∧
        ∀ {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
          {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
          {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
          {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq)) (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
          {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
          {CA : SwFinal99BThinCap R false} {CB : SwFinal99BThinCap R true} {b_clif : Qv.Q.S.κ → ℝ},
          SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA CB b_clif →
          ∃ r_u εp Φ dt re ρc Ks Ke Z,
            SwFinal99BStep0Env R CA CB r_res r_unell δ_far b_clif x₀ δ₀ ρ_graph a_k φ_cut r_u εp Φ dt re ρc Ks Ke Z := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨r_res, ρ_user, cut_extra, α_cut, r_pole, R_col, r_unell, δ_W, δ_far, c_z, L_φ, L_αv,
      b_q, b_w_base, x₀, δ₀, ρ_graph, a_k, φ_str, hQv, hφ_cont, hW_bij, hzp_pos, hZfar⟩ :=
    swFinal99B_step0_qvGraphClamp_and_coreGraph_exists hEx
  exact ⟨r_res, ρ_user, cut_extra, α_cut, r_pole, R_col, r_unell, δ_W, δ_far, c_z, L_φ, L_αv,
    b_q, b_w_base, x₀, δ₀, ρ_graph, a_k, φ_str, hQv,
    fun hGood => swFinal99B_step0_env_of_coreGraph η_fill Qv hLift hEx hQv
      ⟨hφ_cont, hW_bij, hzp_pos, hZfar⟩ hGood⟩

/-- Built-in one-line `SwFinal_99C` typecheck (`hStep1/hStep2/hStep3` abstract `variable`s, zero adapter). -/
theorem swFinal99B_step0_direct_99C_check
    (hStep1 : SwFinal99BForall08F2 fun _ _ _ _ R CA CB rr ru df bc x₀ δ₀ ρg ak fc =>
      ∀ {r_u εp Φ dt re ρc Ks Ke Z}, SwFinal99BStep0Env R CA CB rr ru df bc x₀ δ₀ ρg ak fc r_u εp Φ dt re ρc Ks Ke Z →
        ∃ C Rs u δ εb tp lam ct sc dv σ Φs Ab, SwFinal99BStep1InstAPack R CA CB Z C Rs u δ εb tp lam ct sc dv σ Φs Ab)
    (hStep2 : SwFinal99BForall08F2 fun S1 _ _ _ R CA CB rr ru df bc x₀ δ₀ ρg ak fc =>
      ∀ {r_u εp Φ dt re ρc Ks Ke Z}, SwFinal99BStep0Env R CA CB rr ru df bc x₀ δ₀ ρg ak fc r_u εp Φ dt re ρc Ks Ke Z →
        ∀ {C Rs u δ εb tp lam ct sc dv σ Φs Ab}, SwFinal99BStep1InstAPack R CA CB Z C Rs u δ εb tp lam ct sc dv σ Φs Ab →
          SwFinal99AZBasesClear (S1 := S1) (swFinalCrossABAllBasePunc C u δ) →
          ∃ f bp bu ρ0 R0 ruc δc Ai, SwFinal99BStep2RawInPack R CA CB x₀ δ₀ εp Φ ρc Ks C u δ f bp bu ρ0 R0 ruc δc Ai)
    (hStep3 : SwFinal99BForall08F2 fun _ sep _ Sel R CA CB rr ru df bc x₀ δ₀ ρg ak fc =>
      ∀ {r_u εp Φ dt re ρc Ks Ke Z}, SwFinal99BStep0Env R CA CB rr ru df bc x₀ δ₀ ρg ak fc r_u εp Φ dt re ρc Ks Ke Z →
        ∀ {C Rs u δ εb tp lam ct sc dv σ Φs Ab}, SwFinal99BStep1InstAPack R CA CB Z C Rs u δ εb tp lam ct sc dv σ Φs Ab →
          ∀ {f bp bu ρ0 R0 ruc δc Ai}, SwFinal99BStep2RawInPack R CA CB x₀ δ₀ εp Φ ρc Ks C u δ f bp bu ρ0 R0 ruc δc Ai →
            ∃ bq bw Ai' Ao, SwFinal99AStep3OutAndCrossPack sep Sel R CA CB Z C u δ bq bw Ai' Ao) :
    Poincare4DModern.Core.hP1A_v3 :=
  swFinal99B_hP1A_v3_of_staticEnv_4step_DAG swFinal99B_step0_uncond hStep1 hStep2 hStep3

end Step0Uncond

#print axioms Poincare4DModern.Core.swFinal99B_step0_env_of_coreGraph
#print axioms Poincare4DModern.Core.swFinal99B_step0_uncond
#print axioms Poincare4DModern.Core.swFinal99B_step0_direct_99C_check

end Poincare4DModern.Core
