/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step2ZslotExtra4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstB_03A_Step2AdaptAndSplice4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstB_03B_Step2Wire03C3ExtFamily4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Unconditional Step 2 Closure (`SwFinal_99B_Step2Uncond4D`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step2Uncond4D`)

Assembles `SwFinal_99B_Step2ZslotExtra{A_,}4D` + `SwFinal_InstB_03B` + `SwFinal_InstB_03A`..`03A5`
directly into unconditional **`swFinal99B_step2_uncond`** matching FINAL FROZEN
`SwFinal_99B.hStep2` verbatim, plus the single-line `SwFinal_99C` typecheck
`swFinal99B_step2_direct_99C_check`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

local notation "e2p" => euc4ToEuc2Prod
local notation "p2e" => euc2ProdToEuc4
local notation "snd4" => euc4SndCLM
local notation "Ann" => cdx25B_annulus
local notation "MPT" => modelPuncturedTorus4D
local notation "Usub" => swFinalGroupA4Usub
local notation "pB" => cdxAstra25_partnerBase
local notation "gTor" => swFinalGroupA4Tor
local notation "rCyl" => swFinalOutEnv_retCyl
local notation "USlot" => swFinalRoom01_U_slot_req
local notation "TopAll" => swFinalTopAll
local notation "ThinU" => swFinalE1ThinDonorUnion
local notation "ZeroC" => swFinalZeroCores
local notation "sBump" => swP1MidJ_02D1_shearBump
local notation "zP" => swFinal03_z_p
local notation "DonF" => CdxAstraV3BDonorFamily
local notation "S1H" => SwarmV5.SwarmTorusStage1NeckHandoff
local notation "GenC" => Extra05EGenericCapFamily
local notation "St3O" => P1APreparedStage3Output_v5
local notation "DETI" => TwoScaleGenuineSmoothCInfDETInput

section Step2Uncond

/-- **Unconditional Step 2 Closure (`swFinal99B_step2_uncond`)** matching FINAL FROZEN
`SwFinal_99B.hStep2` verbatim with zero extra hypotheses. -/
theorem swFinal99B_step2_uncond :
    SwFinal99BForall08F2 fun S1 _ _ _ R CA CB rr ru df bc x₀ δ₀ ρg ak fc =>
      ∀ {r_u εp Φ dt re ρc Ks Ke Z},
        SwFinal99BStep0Env R CA CB rr ru df bc x₀ δ₀ ρg ak fc r_u εp Φ dt re ρc Ks Ke Z →
        ∀ {C Rs u δ εb tp lam ct sc dv σ Φs Ab},
          SwFinal99BStep1InstAPack R CA CB Z C Rs u δ εb tp lam ct sc dv σ Φs Ab →
          SwFinal99AZBasesClear (S1 := S1) (swFinalCrossABAllBasePunc C u δ) →
          ∃ f bp bu ρ0 R0 ruc δc Ai,
            SwFinal99BStep2RawInPack R CA CB x₀ δ₀ εp Φ ρc Ks C u δ f bp bu ρ0 R0 ruc δc Ai := by
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx rr ρu ce αc rp Rc ru δW df cz Lφ Lα bq0 bwb x₀ δ₀ ρg ak fc
    hQv oc probe ε S1 sep Z_res G Sel R CA CB bc hGood r_u εp Φ dt re ρc Ks Ke Z hEnv
    C Rs u δ εb tp lam ct sc dv σ Φs Ab hP1 _hZbase
  let J := Bool × S2BPuncIdx Sel
  let torOf (i : J) : SwarmV5.SwarmStage1ParPunctureIdx S1 := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
  let isB (i : J) : Bool := swFinalGroupA4IsB Sel i.2
  let θ_exit (i : J) : ℝ := swFinalSeamAB_thetaExit (isB i) i.1 (tp i.2)
  let φ_exit (i : J) : ℝ := swFinalSeamAB_phiExit (isB i) i.1 (tp i.2)
  let Z_se_env := swFinal99BStep2ZslotExtra (S1 := S1) (Sel := Sel) R df x₀ r_u εp Φ dt re Ks
  let Z_adapt (i : J) : Set M := swFinalInstB03AZadapt Φs Ab i
  let Z_oth (i : J) : Set M := swFinalInstB03AZadaptOther Φs Ab i
  let Z_se (i : J) : Set M := Z_se_env i ∪ Z_oth i
  -- Unpack `hP1.hDock_A4` cleanly
  obtain ⟨hPar, htp_raw, hΦ_cd, hΦ_bij, hΦ_inj, hΦ_pw, _, hΦ_N, hΦ_clear_all, _, hStrip_U, hΦ_tor, _, hΦ_ev_raw⟩ :=
    hP1.hDock_A4
  obtain ⟨hBend_pw, _, hBend_U, hBend_clear, hBend_inU⟩ := hP1.hBend_geom
  have htp_isB (p : S2BPuncIdx Sel) :
      if swFinalGroupA4IsB Sel p
        then -(5 / 4 : ℝ) ≤ tp p - lam p / 4 ∧ tp p + lam p / 4 ≤ -(3 / 4)
        else -(3 / 4 : ℝ) ≤ tp p - lam p / 4 ∧ tp p + lam p / 4 ≤ -(1 / 4) := by
    have h := htp_raw p
    have hlr : swFinalGroupA4IsB Sel p = !((Sel.partner p.1 p.2).1).2.1.isLeft := by
      dsimp only [swFinalGroupA4IsB]
      have h0 : ∀ {α β : Type} (s : α ⊕ β), s.isRight = !s.isLeft := fun s => by cases s <;> rfl
      exact h0 _
    rw [hlr]
    cases hL : ((Sel.partner p.1 p.2).1).2.1.isLeft <;>
      simp only [hL, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> exact h
  have hΦ_eval (p : S2BPuncIdx Sel) (s₁ s₂ r_v : ℝ) (u_d : Euc 2) (hr : 3 / 4 ≤ r_v) (hu : ‖u_d‖ = 1) :
      Φs p (p2e (WithLp.toLp 2 ![s₁, s₂], r_v • u_d)) =
        (S1.t (gTor Sel p).1).torusMap (gTor Sel p).2 (if swFinalGroupA4IsB Sel p then
          torusThickMap (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
            (rotAngle2D (lam p * s₁) (rotAngle2D (tp p) torusBaseE0))
            ((1 + ct p * (r_v - 1)) • tgReflX2D false u_d)
        else
          torusThickMap (rotAngle2D (lam p * s₁) (rotAngle2D (tp p) torusBaseE0))
            (rotAngle2D s₂ torusAntiE0)
            ((1 + ct p * (r_v - 1)) • u_d)) := by
    cases hB : swFinalGroupA4IsB Sel p
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact (hΦ_ev_raw p s₁ s₂ r_v u_d hr hu).1 hB
    · simp only [↓reduceIte]; exact (hΦ_ev_raw p s₁ s₂ r_v u_d hr hu).2 hB
  -- Core `Z_slot_extra` + `LowBand` + `Z_adapt` + `Z_other_adapt` properties
  obtain ⟨hZse_env_cl, hZse_env_sub_Z, hLowBand_clear, hKslot_other_sub, hOwnAbove_red, _, _, _⟩ :=
    swFinal99B_step2_ZslotExtra_core_props hQv hGood hEnv
  have hZadapt_p (i : J) :=
    swFinalInstB03A4_Zadapt_props_of_Uslot (c_tot := ct) i (hPar i.2).1 (hPar i.2).2.1 (htp_isB i.2)
      (hΦ_cd i.2) (hΦ_tor i.2) (hStrip_U i) (hΦ_eval i.2) (hBend_U i)
  have hZoth_p (i : J) :=
    swFinalInstB03A4_Zadapt_other_props (c_tot := ct) (fun p => (hPar p).1) (fun p => (hPar p).2.1)
      htp_isB hΦ_cd hΦ_pw hΦ_N hΦ_tor hStrip_U hΦ_eval hBend_U i
  -- `03B` corner / slot / `z_p` separation / exit-angle / `W_user` supplies
  have hCorner03B (l : Qv.Q.S.κ) :
      0 < δ₀ l ∧ df l ≤ δ₀ l ∧ 0 < εp l ∧ εp l < 1 / 2 ∧
      ‖(x₀ l).1‖ + 4 * δ₀ l < Qv.Q.bandStart l ∧
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m + 4 * δ₀ l < ‖(x₀ l).1 - (S1.C l).u m‖) ∧
      ContDiff ℝ ∞ (ak l) ∧ (∀ v : Euc 2, ‖ak l v - (x₀ l).1‖ ≤ δ₀ l / 4) ∧
      (∀ v : Euc 2, ‖v‖ ≤ (1 + εp l) * (S1.ρ l).1 → ‖ak l v - (x₀ l).1‖ ≤ df l / 8) ∧
      (∀ u' v : Euc 2, ‖u' - (x₀ l).1‖ ≤ δ₀ l → ‖v‖ ≤ (1 + εp l) * (S1.ρ l).1 →
        (Φ l).toEquiv (p2e (u', v)) = p2e (u' + (ak l v - (x₀ l).1), v)) ∧
      (1 + εp l) * (S1.ρ l).1 ≤ ρg l ∧
      (∀ u' v : Euc 2, ‖u'‖ ≤ 1 → ‖v‖ ≤ ρg l →
        ((Qv.Q.S.whitney l).extMap (p2e (u', v)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l ↔ u' = ak l v)) := by
    have hC := hEnv.hCornerParams l; have hS := hQv.hS2B l
    exact ⟨hC.2.1, (hQv.hClamp l).1, hC.2.2.2.2.2.1, hC.2.2.2.2.2.2.1, hS.2.2.2.2.1,
      fun m => by linarith [hS.2.2.2.2.2.1 m, ((S1.δ l).2 m).2],
      hC.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.1,
      fun v hv => (hC.2.2.2.2.2.2.2.2.2.2.2.1 v hv).trans (min_le_right _ _),
      hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hC.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hSlot03B (i : J) : let l := pB Sel i.2
      0 < ρc i ∧ ρc i ≤ df l / 16 ∧ ‖(zP R i).1 - (x₀ l).1‖ < df l / 4 ∧ 2 * ρc i < ‖(zP R i).1 - (x₀ l).1‖ := by
    have hS := hEnv.hSlotParams i
    exact ⟨hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1,
      hQv.hz_near (pB Sel i.2) ((R i.1).num.offset_pos i.2) (hGood.h04A.hCut i)
        ((R i.1).num.offset_bd i.2) ((R i.1).num.width_pos i.2) ((R i.1).num.width_bd i.2)
        ((R i.1).torus i.2) (zP R i) (swFinal03_z_p_props R i).2.2.2.1,
      hS.2.2.2.2.2.2.2.2⟩
  have hZp_pw (i j : J) (hji : j ≠ i) (hb : pB Sel j.2 = pB Sel i.2) :
      2 * ρc i + 2 * ρc j < ‖(zP R i).1 - (zP R j).1‖ :=
    swFinalInstB03A4_sameBase_zp_sep_of_Kslot_pw (fun k : J => pB Sel k.2) (swFinal99BWstr (Qv := Qv) Φ)
      (fun k => (zP R k).1) ρc Ks (fun k => (hSlot03B k).1) hEnv.hKslot_pw (fun k u' hu' => by
        rw [hEnv.hKslot_eq k]; refine Or.inl (Or.inl (Or.inl ⟨p2e (u', 0), ?_, rfl⟩))
        have hε0 := (hEnv.hCornerParams (pB Sel k.2)).2.2.2.2.2.1
        have hρ0 := (S1.ρ (pB Sel k.2)).2.1
        have hsb0 := swFinal99B_step2_shearBump_eq_zero
          (R_sync := (1 + εp (pB Sel k.2) / 2) * (S1.ρ (pB Sel k.2)).1)
          (R_mid := (1 + εp (pB Sel k.2)) * (S1.ρ (pB Sel k.2)).1)
          (s := 0) (by nlinarith) (by nlinarith) le_rfl (by nlinarith)
        change ‖(e2p (p2e (u', (0 : Euc 2)))).2‖ ≤ (1 + εp (pB Sel k.2)) * (S1.ρ (pB Sel k.2)).1 ∧ _
        simp only [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero, hsb0, zero_smul, add_zero]
        exact ⟨by nlinarith, hu'⟩) hji hb
  have hAng (i : J) := swFinalInstB03A_exitAngles_and_noBack (isB i) i.1 (hPar i.2).1 (htp_isB i.2)
  have hTop_p := swV3BSub32_04B_topAll_isClosed_and_clear hGood.h04A
  have hTop_disj_S1 (k : Qv.Q.S.κ) : Disjoint (S1.T k).stage.toThickened.thickening (TopAll CA CB) :=
    (hTop_p.2.mono_right (subset_union_left.trans'
      ((subset_iUnion (fun m => (S1.T m).stage.toThickened.thickening) k).trans
        (subset_union_left.trans subset_union_left)))).symm
  have hRetHalf_sub_S1 (k : Qv.Q.S.κ) :
      swP1Wire03BRetHalf S1 k ⊆ (S1.T k).stage.toThickened.thickening := by
    have h1 : swP1Wire03BRetHalf S1 k ⊆ S1.B.swarmRetainedBase S1.ρ k := by
      rintro _ ⟨_, ⟨⟨u', v'⟩, ⟨⟨huH, huR⟩, hv'⟩, rfl⟩, rfl⟩
      let p : StandardHandle := (⟨u', mem_closedBall_zero_iff.mpr (huH.le.trans (by norm_num))⟩, ⟨v', hv'⟩)
      exact ⟨handleToEuc4 p, ⟨p, huR, rfl⟩, rfl⟩
    exact h1.trans (by rw [S1.stage1_thickening_eq k]; exact subset_union_left)
  have hOpenTor_sub_S1 (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
      swP1Wire03BOpenTor S1 t ⊆ (S1.T t.1).stage.toThickened.thickening :=
    fun _ hy => S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1, image_mono sdiff_subset hy⟩)
  -- Call `SwFinal_InstB_03B` (`swFinalInstB03B_step2_wire03C3_extFamily`)
  obtain ⟨A_ext, b_pole, R_v, δ_eff, q_eff, ρ_eff, R_hi, δ_ceil, V_ent,
      hExt_pw, _, hExt_thinD, hExt_allBase, hExt_zeroC, hExt_N, _, hExt_obs, hExt_i⟩ :=
    swFinalInstB03B_step2_wire03C3_extFamily hEx.toFull hGood
      hP1.hInstA.hC_punc_lower hP1.hInstA.hBase_lf hP1.hInstA.hBase_P1
      x₀ δ₀ df ρg εp ak Φ ρc hCorner03B hSlot03B hZp_pw
      isB Prod.fst (fun _ => false) θ_exit φ_exit
      (fun i => 1 + ct i.2 / 16) (fun i => min (lam i.2 / 16) (1 / 64))
      (fun i => (hAng i).1) (fun i => (hAng i).2.1) (fun i => (hAng i).2.2.1) (fun i => (hAng i).2.2.2)
      (fun i => by linarith [(hPar i.2).2.2.1])
      (fun i => lt_min (by linarith [(hPar i.2).1]) (by norm_num))
      (fun _ => (TopAll CA CB)ᶜ) (fun _ => hTop_p.1.isOpen_compl)
      (fun i => (hRetHalf_sub_S1 (torOf i).1).trans (disjoint_left.mp (hTop_disj_S1 (torOf i).1)))
      (fun i => (hOpenTor_sub_S1 (torOf i)).trans (disjoint_left.mp (hTop_disj_S1 (torOf i).1)))
      Z_adapt (fun i => (hZadapt_p i).1) (fun i => (hZadapt_p i).2.1) (fun i => (hZadapt_p i).2.2)
      Z_se (fun i => (hZse_env_cl i).union (hZoth_p i).1)
      (fun i a ha ha0 ha1 hgt16 v hv1 => by
        rintro (hmem | hmem)
        · let θ_a : BoundaryS1 := ⟨rotAngle2D (a 0) torusBaseE0,
            mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
          let φ_a : BoundaryS1 := ⟨rotAngle2D (a 1) torusBaseE0,
            mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
          have hyTor : (S1.t (torOf i).1).torusMap (torOf i).2.1 (sub24Prot_torAngleChart (p2e (a, v))) ∈
              (S1.t (torOf i).1).torusMap (torOf i).2.1 '' MPT :=
            ⟨_, ⟨((θ_a, φ_a), ⟨v, mem_closedBall_zero_iff.mpr hv1⟩), ⟨hgt16.le, trivial⟩, rfl⟩, by
              simp [sub24Prot_torAngleChart, euc4ToEuc2Prod_euc2ProdToEuc4, θ_a, φ_a]⟩
          exact Set.disjoint_left.mp (hEnv.hStage1Tori (torOf i).1 (torOf i).2.1) (hZse_env_sub_Z i hmem) hyTor
        · exact (hZoth_p i).2.2 a v ha0 ha1 hgt16 hv1
            (swFinal99B_step2_corridor_subset_corridorPred (isB i) i.1 (hPar i.2).1 (htp_isB i.2) ha) hmem)
      (fun Φ_str n_av u_av r_av hΦ_snd hΦ_out hΦ_Wstr _ hHasSib i => by
        refine disjoint_union_right.mpr
          ⟨swFinal99B_step2_ZslotExtra_retAvoid hQv hGood hEnv Φ_str n_av u_av r_av hΦ_snd hΦ_out hΦ_Wstr hHasSib i, ?_⟩
        have hufix_half : ‖(x₀ (torOf i).1).1‖ + (15 / 4 : ℝ) * δ₀ (torOf i).1 < 1 / 2 := by
          linarith [(hCorner03B (torOf i).1).1, (hCorner03B (torOf i).1).2.2.2.2.1, Qv.Q.bandStart_lt_half (torOf i).1]
        have hufix_punc (m : Fin (S1.C (torOf i).1).g) :
            (S1.δ (torOf i).1).1 m + (15 / 4 : ℝ) * δ₀ (torOf i).1 < ‖(x₀ (torOf i).1).1 - (S1.C (torOf i).1).u m‖ := by
          linarith [(hCorner03B (torOf i).1).1, (hCorner03B (torOf i).1).2.2.2.2.2.1 m]
        have hSub : swP1Wire03C0RetHalfAvoid (Φ_str (torOf i).1) S1 (torOf i).1 (u_av i) (r_av i) ⊆
            S1.B.swarmRetainedBase S1.ρ (torOf i).1 := by
          have h1 := swP1Wire03C0_retHalfAvoid_subset_retHalf (Φ_str (torOf i).1) S1 (torOf i).1 (u_av i) (r_av i)
            (x₀ (torOf i).1).1 hufix_half hufix_punc (hΦ_snd _) (hΦ_out _)
          rintro _ hx
          rcases h1 hx with ⟨_, ⟨⟨u', v'⟩, ⟨⟨huH, huR⟩, hv'⟩, rfl⟩, rfl⟩
          let p : StandardHandle := (⟨u', mem_closedBall_zero_iff.mpr (huH.le.trans (by norm_num))⟩, ⟨v', hv'⟩)
          exact ⟨handleToEuc4 p, ⟨p, huR, rfl⟩, rfl⟩
        exact (hZoth_p i).2.1.mono_left hSub)
      hLowBand_clear
  -- Helper: `i = swFinalGroupF_slot Sel x j` via `swFinalGroupF_slot_bijective`
  have hExt_Uslot (i : J) : (A_ext i).F '' Ann ⊆ USlot sep G Sel R CA CB i := by
    obtain ⟨⟨x, j⟩, hEq⟩ := (swFinalGroupF_slot_bijective Sel).2 i
    dsimp only at hEq
    have hown : swFinalGroupF_owner Sel i = x := by rw [← hEq]; exact swFinalGroupF_owner_slot Sel x j
    rintro y hy
    have hhi := hExt_i i
    have hN : y ∈ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i) := by
      rw [hown]; exact hExt_N x j (hEq ▸ hy)
    have hObs : y ∉ swFinalSlotObs sep (swFinalGroupF_owner Sel i).1 := by
      rw [hown]; exact Set.disjoint_left.mp (hExt_obs x j) (hEq ▸ hy)
    have hZero : y ∉ ZeroC G Sel := by
      intro hz; rcases mem_iUnion.mp hz with ⟨y0, hy0⟩
      exact Set.disjoint_left.mp (hExt_zeroC i y0) hy hy0
    have hTop : y ∉ TopAll CA CB := hhi.2.2.2.2.2.2.2.2.2.2.2.2.1 (hhi.2.2.2.2.2.2.2.2.2.2.2.1 hy)
    exact ⟨⟨⟨hN, hObs⟩, hZero⟩, hTop⟩
  -- Call `SwFinal_InstB_03A` (`swFinalInstB03A_splice_to_step2_pack`)
  obtain ⟨ρ_0, A_in₀, hInstB_raw, hρ0_bd, hIn₀_poleRim, hIn₀_ceil, hIn₀_otherK, hIn₀_ownAbove⟩ :=
    swFinalInstB03A_splice_to_step2_pack hEx.toFull hGood
      x₀ δ₀ Φ Ks Z hEnv.hClosed (fun i => (hEnv.hKslot_sub_Kenv i).trans (hEnv.hK_sub_Z i))
      C u δ hP1.hInstA.hCollar hP1.hInstA.hBase_pw hP1.hInstA.hBase_lf
      tp lam ct sc dv σ Φs Ab hPar hΦ_cd hΦ_bij hΦ_inj hΦ_pw
      (fun p => (hΦ_clear_all p).mono_right fun _ hy => by
        rcases hy with hyT | hyZ
        · exact Or.inl (Or.inl (Or.inr hyT))
        · exact Or.inr hyZ)
      (fun i w hwU hw1 hgt1 _ => hStrip_U i w hwU (by
        cases hP : i.1 <;> simp only [hP, Bool.false_eq_true, ↓reduceIte] at hw1 <;>
          [exact le_of_lt (by rw [abs_of_neg (by linarith)]; linarith);
           exact le_of_lt (by rw [abs_of_pos (by linarith)]; linarith)]) (by
        cases hP : i.1 <;> simp only [hP, Bool.false_eq_true, ↓reduceIte] at hw1 <;>
          [exact le_of_lt (by rw [abs_of_neg (by linarith)]; linarith);
           exact le_of_lt (by rw [abs_of_pos (by linarith)]; linarith)]) hgt1)
      hΦ_eval hP1.hRim_bend hP1.hBend_outerRim hBend_pw hBend_U hBend_clear hBend_inU hP1.hBase_dockStripClear
      (fun _ => false) b_pole (fun i => (zP R i).1) R_v δ_eff q_eff ρ_eff R_hi ρc δ_ceil A_ext
      (fun i => let h := hExt_i i; ⟨h.1, lt_of_lt_of_le h.2.1 (min_le_right _ _), h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
      hExt_pw hExt_Uslot (fun i => disjoint_iUnion_right.mpr (hExt_thinD i)) hExt_allBase
      (fun i j hji => let h := hExt_i i;
        (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mono_left h.2.2.2.2.2.2.2.2.2.2.2.1).mono_right
          ((hKslot_other_sub i j hji).trans subset_union_left))
      (fun i => by
        have h := hExt_i i
        have hb : pB Sel i.2 = (torOf i).1 := swFinal99B_step2_base_eq i
        refine hOwnAbove_red i ((A_ext i).F '' Ann) (R_hi i) h.2.2.2.2.2.2.1 (hb ▸ h.2.2.2.2.2.2.2.1)
          ((h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mono_left h.2.2.2.2.2.2.2.2.2.2.2.1).mono_right subset_union_left)
          (fun u' hu' v' hv1 hv2 => ?_)
        have hceil := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u' hu' v' hv1 (hb ▸ hv2)
        dsimp only [swFinal99BWstr]; rw [hb]; exact hceil)
      (fun i j hji => let h := hExt_i i;
        (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mono_left h.2.2.2.2.2.2.2.2.2.2.2.1).mono_right
          ((subset_iUnion₂ (s := fun k _ => Z_adapt k) j hji).trans subset_union_right))
      (fun i q => (hExt_i i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q)
      (fun i q => by
        have hb : pB Sel i.2 = (torOf i).1 := swFinal99B_step2_base_eq i
        have h := (hExt_i i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q
        rw [hb]; exact h)
      (fun i u' hu' v' hv1 hv2 => by
        have hb : pB Sel i.2 = (torOf i).1 := swFinal99B_step2_base_eq i
        have h := hExt_i i
        have hu2 : u' ∈ Metric.closedBall (zP R i).1 (2 * ρc i) :=
          Metric.closedBall_subset_closedBall (by linarith [(hSlot03B i).1]) hu'
        have hv2' : ‖v'‖ ≤ 1 + εp (torOf i).1 / 4 := by linarith [h.2.2.2.2.2.2.2.2.2.1]
        have hceil := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u' hu2 v' hv1 hv2'
        rw [hb]; exact hceil)
      (fun i => by
        have hb : pB Sel i.2 = (torOf i).1 := swFinal99B_step2_base_eq i
        have h := hExt_i i; have hC := hCorner03B (pB Sel i.2); have hS := hSlot03B i
        refine swFinalInstB03A4_ceil_sub_Zout x₀ δ₀ df εp ak Φ (fun k => (zP R k).1) ρc R_hi δ_ceil Z i
          ⟨hC.1, hC.2.1, hC.2.2.1, fun v _ => hC.2.2.2.2.2.2.2.1 v, hC.2.2.2.2.2.2.2.2.2.1⟩
          ⟨hS.2.1, hS.2.2.1⟩ (hb ▸ h.2.2.2.2.2.2.2.1)
          (by rw [hb]; linarith [h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1])
          (fun u' v hu' hv => hEnv.hK_sub_Z i (by
            rw [hEnv.hKenv_eq i]
            refine Or.inl (Or.inl (Or.inl ⟨p2e (u', v), ⟨?_, ?_⟩, rfl⟩))
            · rw [(hEnv.hCornerParams (pB Sel i.2)).2.2.2.2.1, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu'
            · rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv)))
      (fun i z hz => by
        rcases (hExt_i i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 z hz with hnot | ⟨a, v, ha, hv1, hv2, hs, _, hEq⟩
        · exact Or.inl hnot
        · exact Or.inr ⟨a, v, ha, hv1, hv2, hs, hEq⟩)
  exact ⟨fun i => false == σ i.2, b_pole, fun i => swFinalSeamAB_flankRefl (isB i) i.1,
    ρ_0, R_hi, ρc, δ_ceil, A_in₀, {
      hInstB_raw := hInstB_raw
      hρ0_pos := fun i => (hρ0_bd i).1
      hρ0_le := fun i => ⟨lt_of_le_of_lt (hρ0_bd i).2 (hExt_i i).2.2.2.2.2.1,
        ((hρ0_bd i).2.trans (hExt_i i).2.2.2.2.2.1.le)⟩
      hR0_gt1 := fun i => (hExt_i i).2.2.2.2.2.2.1
      hR0_lt_eps := fun i => by rw [swFinal99B_step2_base_eq i]; exact (hExt_i i).2.2.2.2.2.2.2.1
      hru_pos := fun i => (hSlot03B i).1
      hδc_pos := fun i => (hExt_i i).2.2.2.2.2.2.2.2.1
      hIn₀_poleRim := hIn₀_poleRim
      hIn₀_cylCeiling := hIn₀_ceil
      hIn₀_disj_otherKslot := hIn₀_otherK
      hIn₀_disj_ownAbove := hIn₀_ownAbove
    }⟩

/-- Single-line `SwFinal_99C` typecheck plugging `swFinal99B_step2_uncond` directly into
FINAL FROZEN `swFinal99B_hP1A_v3_of_staticEnv_4step_DAG` (zero adapter lemmas). -/
theorem swFinal99B_step2_direct_99C_check
    (hStep0 :
      ∀ (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
        {P : DETI r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
        (Qv : St3O (stage4TwoRoundEta_v4 η_fill) P) (hLift : SwarmCliffordModelLiftEq_v5 Qv),
        Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
        ∃ (r_res ρ_user cut_extra α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ)
          (b_q b_w_base : Qv.Q.S.κ → Bool) (x₀ : Qv.Q.S.κ → ClosedD2) (δ₀ ρ_graph : Qv.Q.S.κ → ℝ)
          (a_k : Qv.Q.S.κ → Euc 2 → Euc 2) (φ_cut : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2),
          SwFinal99BQvGraphClamp (hLift := hLift) r_res ρ_user cut_extra α_cut r_pole R_col r_unell
            δ_W δ_far c_z L_φ L_αv b_q b_w_base x₀ δ₀ ρ_graph a_k φ_cut ∧
          ∀ {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
            {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {S1 : S1H Qv hLift}
            {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
            {G : GenC (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq)) (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
            {Sel : Extra05EPunctureSelection G} {R : Bool → DonF Sel}
            {CA : SwFinal99BThinCap R false} {CB : SwFinal99BThinCap R true} {b_clif : Qv.Q.S.κ → ℝ},
            SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA CB b_clif →
            ∃ r_u εp Φ dt re ρc Ks Ke Z,
              SwFinal99BStep0Env R CA CB r_res r_unell δ_far b_clif x₀ δ₀ ρ_graph a_k φ_cut r_u εp Φ dt re ρc Ks Ke Z)
    (hStep1 : SwFinal99BForall08F2 fun _ _ _ _ R CA CB rr ru df bc x₀ δ₀ ρg ak fc =>
      ∀ {r_u εp Φ dt re ρc Ks Ke Z}, SwFinal99BStep0Env R CA CB rr ru df bc x₀ δ₀ ρg ak fc r_u εp Φ dt re ρc Ks Ke Z →
        ∃ C Rs u δ εb tp lam ct sc dv σ Φs Ab, SwFinal99BStep1InstAPack R CA CB Z C Rs u δ εb tp lam ct sc dv σ Φs Ab)
    (hStep3 : SwFinal99BForall08F2 fun _ sep _ Sel R CA CB rr ru df bc x₀ δ₀ ρg ak fc =>
      ∀ {r_u εp Φ dt re ρc Ks Ke Z}, SwFinal99BStep0Env R CA CB rr ru df bc x₀ δ₀ ρg ak fc r_u εp Φ dt re ρc Ks Ke Z →
        ∀ {C Rs u δ εb tp lam ct sc dv σ Φs Ab}, SwFinal99BStep1InstAPack R CA CB Z C Rs u δ εb tp lam ct sc dv σ Φs Ab →
          ∀ {f bp bu ρ0 R0 ruc δc Ai}, SwFinal99BStep2RawInPack R CA CB x₀ δ₀ εp Φ ρc Ks C u δ f bp bu ρ0 R0 ruc δc Ai →
            ∃ bq bw Ai' Ao, SwFinal99AStep3OutAndCrossPack sep Sel R CA CB Z C u δ bq bw Ai' Ao) :
    Poincare4DModern.Core.hP1A_v3 :=
  swFinal99B_hP1A_v3_of_staticEnv_4step_DAG hStep0 hStep1 swFinal99B_step2_uncond hStep3

end Step2Uncond

#print axioms Poincare4DModern.Core.swFinal99B_step2_uncond
#print axioms Poincare4DModern.Core.swFinal99B_step2_direct_99C_check

end Poincare4DModern.Core
