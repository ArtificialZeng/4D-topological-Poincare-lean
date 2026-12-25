/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step2ZslotExtraA_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C0_WideStraightBaseChart4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Step 2 `Z_slot_extra` `RetHalfAvoid` Clearance (`Step2ZslotExtra4D`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step2ZslotExtra4D`)

Proves `swFinal99B_step2_ZslotExtra_retAvoid` matching `SwFinal_InstB_03B.hZse_retAvoid` verbatim.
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

open private swOutEnv_scale_torusChordMap from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_OutEnv_StaticPoleBoxEnvelope4D

local notation "e2p" => euc4ToEuc2Prod
local notation "p2e" => euc2ProdToEuc4
local notation "pB" => cdxAstra25_partnerBase
local notation "rCyl" => swFinalOutEnv_retCyl
local notation "TD" => swFinalThinDonor
local notation "sBump" => swP1MidJ_02D1_shearBump
local notation "zP" => swFinal03_z_p
local notation "DonF" => CdxAstraV3BDonorFamily
local notation "S1H" => SwarmV5.SwarmTorusStage1NeckHandoff
local notation "GenC" => Extra05EGenericCapFamily
local notation "St3O" => P1APreparedStage3Output_v5
local notation "DETI" => TwoScaleGenuineSmoothCInfDETInput

section Step2ZslotExtraRetAvoid

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : DETI r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : St3O (stage4TwoRoundEta_v4 η_fill) P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift} {S1 : S1H Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : GenC (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq)) (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- Exact `SwFinal_InstB_03B.hZse_retAvoid` clearance for `swFinal99BStep2ZslotExtra`. -/
theorem swFinal99B_step2_ZslotExtra_retAvoid
    {r_res ρ_user cut_extra α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ}
    {b_q b_w_base : Qv.Q.S.κ → Bool} {x₀ : Qv.Q.S.κ → ClosedD2} {δ₀ ρ_graph : Qv.Q.S.κ → ℝ}
    {a_k : Qv.Q.S.κ → Euc 2 → Euc 2} {φ_cut : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2}
    (hQv : SwFinal99BQvGraphClamp (hLift := hLift) r_res ρ_user cut_extra α_cut r_pole R_col
      r_unell δ_W δ_far c_z L_φ L_αv b_q b_w_base x₀ δ₀ ρ_graph a_k φ_cut)
    {probe : Sub24ForeignBaseProbe Qv hLift} {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_res : Set M}
    {R : Bool → DonF Sel} {CA_ext : SwFinal99BThinCap R false} {CB_ext : SwFinal99BThinCap R true}
    {b_clif : Qv.Q.S.κ → ℝ}
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif)
    {r_u ε_post : Qv.Q.S.κ → ℝ} {Φ_l : Qv.Q.S.κ → SmoothEucDiffeo 4}
    {d_thin r_exp ρ_cap : Bool × S2BPuncIdx Sel → ℝ}
    {K_out_slot K_out_env : Bool × S2BPuncIdx Sel → Set M} {Z_out_env : Set M}
    (hEnv : SwFinal99BStep0Env R CA_ext CB_ext r_res r_unell δ_far b_clif x₀ δ₀ ρ_graph a_k φ_cut
      r_u ε_post Φ_l d_thin r_exp ρ_cap K_out_slot K_out_env Z_out_env)
    (Φ_str : Qv.Q.S.κ → SmoothEucDiffeo 4)
    (n_av : Bool × S2BPuncIdx Sel → ℕ)
    (u_av : ∀ i, Fin (n_av i) → Euc 2) (r_av : ∀ i, Fin (n_av i) → ℝ)
    (hΦ_snd : ∀ l z, euc4SndCLM ((Φ_str l).toEquiv z) = euc4SndCLM z)
    (hΦ_out : ∀ l u v, ¬ (u ∈ Metric.ball (x₀ l).1 ((15 / 4 : ℝ) * δ₀ l) ∧ ‖v‖ < 7 / 4) →
      (Φ_str l).toEquiv (p2e (u, v)) = p2e (u, v))
    (hΦ_Wstr : ∀ l u v, u ∈ Metric.closedBall (x₀ l).1 ((1 / 2 : ℝ) * δ₀ l) → ‖v‖ ≤ 1 + ε_post l →
      (S1.B.base l).F (S1.ρ l) ((Φ_str l).toEquiv (p2e (u, v))) =
        (Qv.Q.S.whitney l).extMap ((Φ_l l).toEquiv (p2e (u, (S1.ρ l).1 • v))))
    (hHasSib : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i → pB Sel j.2 = pB Sel i.2 →
      ∃ a : Fin (n_av i), u_av i a = (zP R j).1 ∧ r_av i a = 2 * ρ_cap j)
    (i : Bool × S2BPuncIdx Sel) :
    Disjoint (swP1Wire03C0RetHalfAvoid (Φ_str (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1) S1
      (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1 (u_av i) (r_av i))
      (swFinal99BStep2ZslotExtra (S1 := S1) (Sel := Sel) R δ_far x₀ r_u ε_post Φ_l d_thin r_exp K_out_slot i) := by
  let J := Bool × S2BPuncIdx Sel
  have hP := hQv.hP
  obtain ⟨_, _, _, _, _, hWstr_clear_retBase, hLowSlot_u_bd, hRim_sub_Zres⟩ :=
    swFinal99B_step2_ZslotExtra_core_props hQv hGood hEnv
  have hzp_near (j : J) : ‖(zP R j).1 - (x₀ (pB Sel j.2)).1‖ < δ_far (pB Sel j.2) / 4 :=
    hQv.hz_near (pB Sel j.2) ((R j.1).num.offset_pos j.2) (hGood.h04A.hCut j)
      ((R j.1).num.offset_bd j.2) ((R j.1).num.width_pos j.2) ((R j.1).num.width_bd j.2)
      ((R j.1).torus j.2) (zP R j) (swFinal03_z_p_props R j).2.2.2.1
  have hDonThin_sub_full (j : J) :
      swFinal99BDonThin R d_thin j ⊆ ((R j.1).torus j.2).torusMap '' swarmFullThickTorus4D := by
    rintro _ ⟨w, ⟨hq, hv⟩, rfl⟩; dsimp only [Function.comp_apply]
    rw [swOutEnv_scale_torusChordMap (hq.trans (by norm_num)) (hv.trans ((hEnv.hSlotParams j).2.1.trans (by norm_num)))]
    refine ⟨torusChordMap (p2e ((e2p w).1, (1 / 2 : ℝ) • (e2p w).2)),
      SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (hq.trans (by norm_num)) ?_, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    nlinarith [(hEnv.hSlotParams j).2.1, norm_nonneg (e2p w).2]
  have hFull_cl (j : J) : IsClosed (((R j.1).torus j.2).torusMap '' swarmFullThickTorus4D) :=
    (SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.image_of_continuousOn
      (((R j.1).torus j.2).htor_cd.continuousOn.mono ((R j.1).torus j.2).htor_dom_full)).isClosed
  have hTD_disj_retBase (j : J) (l : Qv.Q.S.κ) :
      Disjoint (S1.B.swarmRetainedBase S1.ρ l) (TD R j) := by
    have hRetT : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq l]; exact subset_union_left
    have hS1 : S1.B.swarmRetainedBase S1.ρ l ⊆ swM1Donor_staticObs Qv S1 :=
      hRetT.trans ((subset_iUnion (fun m => (S1.T m).stage.toThickened.thickening) l).trans
        (subset_union_left.trans subset_union_left))
    exact ((hGood.h04A.hDon j).2.2.2.2.2.1.mono_right hS1).symm
  have hLowSlot_for_disj (j : J) (l : Qv.Q.S.κ) (hne : pB Sel j.2 ≠ l) :
      Disjoint (S1.B.swarmRetainedBase S1.ρ l) (swFinal99BLowSlot R ε_post φ_cut Φ_l ρ_cap j) := by
    let l' := pB Sel j.2
    rw [Set.disjoint_left]
    rintro _ hyRet ⟨z, ⟨hv_hi, hu_bd⟩, rfl⟩
    have hC := hEnv.hCornerParams l'
    have hu_far : ‖(e2p z).1 - (x₀ l').1‖ < (5 / 8 : ℝ) * δ_far l' := hLowSlot_u_bd j z hv_hi hu_bd
    have hu_δ0 : ‖(e2p z).1 - (x₀ l').1‖ ≤ δ₀ l' := by linarith [(hQv.hClamp l').1, hP.hδfar_pos l']
    have hΦ_eq : (Φ_l l').toEquiv z = p2e ((e2p z).1 + (a_k l' (e2p z).2 - (x₀ l').1), (e2p z).2) := by
      conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
      exact hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (e2p z).1 (e2p z).2 hu_δ0 hv_hi
    let u' : Euc 2 := (e2p z).1 + (a_k l' (e2p z).2 - (x₀ l').1)
    have hak : ‖a_k l' (e2p z).2 - (x₀ l').1‖ ≤ δ_far l' / 8 :=
      (hC.2.2.2.2.2.2.2.2.2.2.2.1 (e2p z).2 hv_hi).trans (min_le_right _ _)
    have hu'_ru : u' ∈ Metric.closedBall (x₀ l').1 (r_u l') := by
      rw [Metric.mem_closedBall, dist_eq_norm,
        show u' - (x₀ l').1 = ((e2p z).1 - (x₀ l').1) + (a_k l' (e2p z).2 - (x₀ l').1) by dsimp only [u']; abel]
      linarith [norm_add_le ((e2p z).1 - (x₀ l').1) (a_k l' (e2p z).2 - (x₀ l').1), hC.2.2.2.2.2.2.2.2.1, hP.hδfar_pos l']
    have hyN_l' : swFinal99BWstr (Qv := Qv) Φ_l l' z ∈ S1.B.N l' := by
      dsimp only [swFinal99BWstr, Function.comp_apply]; rw [hΦ_eq]
      by_cases hv_gt : (S1.ρ l').1 < ‖(e2p z).2‖
      · exact interior_subset (hEnv.hCyl_clear l' u' hu'_ru (e2p z).2 hv_gt hv_hi).1
      · have hv_le : ‖(e2p z).2‖ ≤ (S1.ρ l').1 := le_of_not_gt hv_gt
        have ha_l' : ‖(x₀ l').1‖ + r_u l' ≤ S1.B.a l' := by
          rw [hC.2.2.2.2.1]; linarith [(hQv.hS2B l').2.2.2.2.1, (S1.B.a_room l').1, hC.2.1]
        have hstr_l' : ∀ m : Fin (S1.C l').g, (S1.δ l').1 m + r_u l' < ‖(x₀ l').1 - (S1.C l').u m‖ := fun m => by
          rw [hC.2.2.2.2.1]; linarith [(hQv.hS2B l').2.2.2.2.2.1 m, ((S1.δ l').2 m).2, hC.2.1]
        have hsub := (swFinalOutEnv_retCyl_at_rho_clear_all hGood l' (x₀ l') ha_l' hstr_l').1
        exact S1.B.swarmRetainedBase_sub S1.ρ l' (hsub ⟨p2e (u', (e2p z).2),
          ⟨by simpa [euc4ToEuc2Prod_euc2ProdToEuc4, Metric.mem_closedBall, dist_eq_norm] using hu'_ru,
           by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hv_le⟩, rfl⟩)
    exact Set.disjoint_left.mp (S1.B.N_separated hne) hyN_l' (S1.B.swarmRetainedBase_sub S1.ρ l hyRet)
  let t := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
  have ht1 : pB Sel i.2 = t.1 := swFinal99B_step2_base_eq i
  have hC := hEnv.hCornerParams t.1
  have hufix_half : ‖(x₀ t.1).1‖ + (15 / 4 : ℝ) * δ₀ t.1 < 1 / 2 := by
    linarith [(hQv.hS2B t.1).2.2.2.2.1, Qv.Q.bandStart_lt_half t.1, hC.2.1]
  have hufix_punc (m : Fin (S1.C t.1).g) :
      (S1.δ t.1).1 m + (15 / 4 : ℝ) * δ₀ t.1 < ‖(x₀ t.1).1 - (S1.C t.1).u m‖ := by
    linarith [(hQv.hS2B t.1).2.2.2.2.2.1 m, ((S1.δ t.1).2 m).2, hC.2.1]
  have hRetAv_sub_retHalf :=
    swP1Wire03C0_retHalfAvoid_subset_retHalf (Φ_str t.1) S1 t.1 (u_av i) (r_av i) (x₀ t.1).1
      hufix_half hufix_punc (hΦ_snd t.1) (hΦ_out t.1)
  have hRetAv_sub_retBase :
      swP1Wire03C0RetHalfAvoid (Φ_str t.1) S1 t.1 (u_av i) (r_av i) ⊆ S1.B.swarmRetainedBase S1.ρ t.1 := by
    rintro _ hx
    rcases hRetAv_sub_retHalf hx with ⟨_, ⟨⟨u, v⟩, ⟨⟨huH, huR⟩, hv⟩, rfl⟩, rfl⟩
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (huH.le.trans (by norm_num))⟩, ⟨v, hv⟩)
    exact ⟨handleToEuc4 p, ⟨p, huR, rfl⟩, rfl⟩
  refine disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- Term 1: `⋃ j ≠ i, K_out_slot j`
    refine disjoint_iUnion₂_right.mpr fun j hji => ?_
    rw [hEnv.hKslot_eq j]
    refine disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · -- `LowSlot j`
      by_cases hbj : pB Sel j.2 = t.1
      · rw [Set.disjoint_left]
        rintro _ hyAv ⟨z, ⟨hv_hi, hu_bd⟩, rfl⟩
        have hbj' : pB Sel j.2 = pB Sel i.2 := hbj.trans ht1.symm
        by_cases hv_gt : (S1.ρ (pB Sel j.2)).1 < ‖(e2p z).2‖
        · have hyRet : swFinal99BWstr (Qv := Qv) Φ_l (pB Sel j.2) z ∈ S1.B.swarmRetainedBase S1.ρ t.1 :=
            hRetAv_sub_retBase hyAv
          rw [← hbj] at hyRet
          exact hWstr_clear_retBase (pB Sel j.2) z (hLowSlot_u_bd j z hv_hi hu_bd).le hv_gt hv_hi hyRet
        · have hv_le : ‖(e2p z).2‖ ≤ (S1.ρ (pB Sel j.2)).1 := le_of_not_gt hv_gt
          have hεj0 : 0 < ε_post (pB Sel j.2) := (hEnv.hCornerParams (pB Sel j.2)).2.2.2.2.2.1
          have hρj0 : 0 < (S1.ρ (pB Sel j.2)).1 := (S1.ρ (pB Sel j.2)).2.1
          have hsb0 : sBump ((1 + ε_post (pB Sel j.2) / 2) * (S1.ρ (pB Sel j.2)).1)
              ((1 + ε_post (pB Sel j.2)) * (S1.ρ (pB Sel j.2)).1) ‖(e2p z).2‖ = 0 :=
            swFinal99B_step2_shearBump_eq_zero (by nlinarith) (by nlinarith) (norm_nonneg _) (by nlinarith)
          rw [hsb0, zero_smul, add_zero] at hu_bd
          have hu_near : ‖(e2p z).1 - (x₀ (pB Sel j.2)).1‖ < (3 / 8 : ℝ) * δ_far (pB Sel j.2) := by
            have htri := norm_add_le ((e2p z).1 - (zP R j).1) ((zP R j).1 - (x₀ (pB Sel j.2)).1)
            rw [sub_add_sub_cancel] at htri
            linarith [hzp_near j, (hEnv.hSlotParams j).2.2.2.2.2.2.1]
          have hu_half : (e2p z).1 ∈ Metric.closedBall (x₀ t.1).1 ((1 / 2 : ℝ) * δ₀ t.1) := by
            rw [Metric.mem_closedBall, dist_eq_norm, ← hbj]
            linarith [(hQv.hClamp (pB Sel j.2)).1, hP.hδfar_pos (pB Sel j.2)]
          let v₁ : Euc 2 := ((S1.ρ t.1).1)⁻¹ • (e2p z).2
          have hρt0 : 0 < (S1.ρ t.1).1 := (S1.ρ t.1).2.1
          have hv1_le : ‖v₁‖ ≤ 1 := by
            dsimp only [v₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρt0.le)]
            exact (inv_mul_le_iff₀ hρt0).mpr (by rw [← hbj]; linarith)
          have hW_eq : swFinal99BWstr (Qv := Qv) Φ_l (pB Sel j.2) z =
              (S1.B.base t.1).F (S1.ρ t.1) ((Φ_str t.1).toEquiv (p2e ((e2p z).1, v₁))) := by
            have hv_eq : (S1.ρ t.1).1 • v₁ = (e2p z).2 := by
              dsimp only [v₁]; rw [smul_smul, mul_inv_cancel₀ hρt0.ne', one_smul]
            rw [hΦ_Wstr t.1 (e2p z).1 v₁ hu_half (hv1_le.trans (by linarith [hC.2.2.2.2.2.1])), hv_eq,
              euc2ProdToEuc4_euc4ToEuc2Prod]
            dsimp only [swFinal99BWstr, Function.comp_apply]; rw [hbj]
          rcases hyAv with ⟨_, ⟨_, ⟨⟨u₀, v₀⟩, ⟨⟨hu₀_h, hu₀_r, hu₀_av⟩, hv₀⟩, rfl⟩, rfl⟩, hyAv_eq⟩
          have hInRet (u_i v_i : Euc 2) (h1 : u_i ∈ Metric.ball (x₀ t.1).1 ((15 / 4 : ℝ) * δ₀ t.1)) (h2 : ‖v_i‖ ≤ 1) :
              (Φ_str t.1).toEquiv (p2e (u_i, v_i)) ∈
                handleToEuc4 '' {p : StandardHandle | ∀ m : Fin (S1.C t.1).g, (S1.δ t.1).1 m ≤ ‖(p.1 : Euc 2) - (S1.C t.1).u m‖} := by
            let u' := euc4FstCLM ((Φ_str t.1).toEquiv (p2e (u_i, v_i)))
            have hEq' : (Φ_str t.1).toEquiv (p2e (u_i, v_i)) = p2e (u', v_i) := by
              rw [← euc2ProdToEuc4_euc4ToEuc2Prod ((Φ_str t.1).toEquiv (p2e (u_i, v_i)))]
              change p2e (u', euc4SndCLM ((Φ_str t.1).toEquiv (p2e (u_i, v_i)))) = _
              rw [hΦ_snd t.1]; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
            have hu'_b : u' ∈ Metric.ball (x₀ t.1).1 ((15 / 4 : ℝ) * δ₀ t.1) := by
              by_contra hout
              have hfix := hΦ_out t.1 u' v_i fun h => hout h.1
              have huu' : u_i = u' := by
                have := congrArg euc4FstCLM ((Φ_str t.1).toEquiv.injective (hEq'.trans hfix.symm))
                simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
              exact hout (huu' ▸ h1)
            have hd : ‖u' - (x₀ t.1).1‖ < (15 / 4 : ℝ) * δ₀ t.1 := by
              simpa [Metric.mem_ball, dist_eq_norm] using hu'_b
            have hu'1 : ‖u'‖ ≤ 1 := by
              have htri := norm_add_le (u' - (x₀ t.1).1) (x₀ t.1).1; rw [sub_add_cancel] at htri; linarith
            refine ⟨(⟨u', mem_closedBall_zero_iff.mpr hu'1⟩, ⟨v_i, mem_closedBall_zero_iff.mpr h2⟩), fun m => ?_, hEq'.symm⟩
            have htri := norm_add_le ((x₀ t.1).1 - u') (u' - (S1.C t.1).u m)
            rw [sub_add_sub_cancel, norm_sub_rev (x₀ t.1).1 u'] at htri; linarith [hufix_punc m]
          have hz_ball : (e2p z).1 ∈ Metric.ball (x₀ t.1).1 ((15 / 4 : ℝ) * δ₀ t.1) := by
            rw [Metric.mem_ball, dist_eq_norm]
            have h1 := Metric.mem_closedBall.mp hu_half; rw [dist_eq_norm] at h1; linarith [hC.2.1]
          have hu0_ret : (Φ_str t.1).toEquiv (p2e (u₀, v₀)) ∈
              handleToEuc4 '' {p : StandardHandle | ∀ m : Fin (S1.C t.1).g, (S1.δ t.1).1 m ≤ ‖(p.1 : Euc 2) - (S1.C t.1).u m‖} := by
            by_cases hb0 : u₀ ∈ Metric.ball (x₀ t.1).1 ((15 / 4 : ℝ) * δ₀ t.1)
            · exact hInRet u₀ v₀ hb0 (mem_closedBall_zero_iff.mp hv₀)
            · rw [hΦ_out t.1 u₀ v₀ fun h => hb0 h.1]
              exact ⟨(⟨u₀, mem_closedBall_zero_iff.mpr (hu₀_h.le.trans (by norm_num))⟩, ⟨v₀, hv₀⟩), hu₀_r, rfl⟩
          have hEq_pt := (Φ_str t.1).toEquiv.injective
            (((S1.B.base t.1).chartOK (S1.ρ t.1)).2.2.2.2.1 hu0_ret (hInRet (e2p z).1 v₁ hz_ball hv1_le) (hyAv_eq.trans hW_eq))
          have hu_eq : u₀ = (e2p z).1 := by
            simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (e2p w).1) hEq_pt
          obtain ⟨a, hua, hra⟩ := hHasSib i j hji hbj'
          have hlt := hu₀_av a; rw [hu_eq, hua, hra] at hlt; linarith
      · exact (hLowSlot_for_disj j t.1 hbj).mono_left hRetAv_sub_retBase
    · -- `closure (DonThin j \ rCyl (pB j))`
      by_cases hbj : pB Sel j.2 = t.1
      · exact ((hEnv.hDonThin_disj_retBase j).mono_right (by rw [hbj]; exact hRetAv_sub_retBase)).symm
      · have hcl_sub : closure (swFinal99BDonThin R d_thin j \
            rCyl Qv (pB Sel j.2) (x₀ (pB Sel j.2)) (r_u (pB Sel j.2))
              ((1 + ε_post (pB Sel j.2)) * (S1.ρ (pB Sel j.2)).1)) ⊆
            ((R j.1).torus j.2).torusMap '' swarmFullThickTorus4D :=
          closure_minimal (sdiff_subset.trans (hDonThin_sub_full j)) (hFull_cl j)
        exact ((hGood.hForRet_clear_car j t.1 (Ne.symm hbj)).mono_left hcl_sub |>.mono_right hRetAv_sub_retBase).symm
    · exact ((hGood.h04A.hRet t.1).mono_left hRetAv_sub_retBase).mono_right (hRim_sub_Zres j)
    · exact (hTD_disj_retBase j t.1).mono_left hRetAv_sub_retBase
  · exact ((hEnv.hDonThin_disj_retBase i).mono_right (by rw [ht1]; exact hRetAv_sub_retBase)).symm
  · exact ((hGood.h04A.hRet t.1).mono_left hRetAv_sub_retBase).mono_right (hRim_sub_Zres i)
  · exact (hTD_disj_retBase i t.1).mono_left hRetAv_sub_retBase
  · rw [Set.disjoint_left]
    rintro _ hyAv ⟨_, ⟨z, ⟨hu, hv_lo, hv_hi⟩, rfl⟩⟩
    have hε0 : 0 < ε_post (pB Sel i.2) := (hEnv.hCornerParams (pB Sel i.2)).2.2.2.2.2.1
    have hρ0 : 0 < (S1.ρ (pB Sel i.2)).1 := (S1.ρ (pB Sel i.2)).2.1
    have hv_gt : (S1.ρ (pB Sel i.2)).1 < ‖(e2p z).2‖ := by nlinarith
    have hyRet : swFinal99BWstr (Qv := Qv) Φ_l (pB Sel i.2) z ∈ S1.B.swarmRetainedBase S1.ρ t.1 := hRetAv_sub_retBase hyAv
    rw [← ht1] at hyRet
    exact hWstr_clear_retBase (pB Sel i.2) z hu hv_gt hv_hi hyRet

end Step2ZslotExtraRetAvoid

#print axioms Poincare4DModern.Core.swFinal99B_step2_ZslotExtra_retAvoid

end Poincare4DModern.Core
