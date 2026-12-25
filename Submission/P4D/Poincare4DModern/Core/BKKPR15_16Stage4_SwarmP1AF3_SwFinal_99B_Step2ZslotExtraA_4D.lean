/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_ChainDAGToHP1Av34D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstB_03A5_ZadaptOtherCorridor4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C2A0_NoBacktrackPathGeom4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Step 2 `Z_slot_extra` Definition, Closure, LowBand, `hOwnAbove`, and Corridor Bridge (`Step2ZslotExtraA_4D`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step2ZslotExtraA_4D`)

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

open private swOutEnv_isCompact_eucBox swOutEnv_scale_torusChordMap from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_OutEnv_StaticPoleBoxEnvelope4D
open private swFinalRoom01_isClosed_thinDonor from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_Room01_BaseAndSlotRoomSkeleton4D

local notation "e2p" => euc4ToEuc2Prod
local notation "p2e" => euc2ProdToEuc4
local notation "MPT" => modelPuncturedTorus4D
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

section Step2ZslotExtraA

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : DETI r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : St3O (stage4TwoRoundEta_v4 η_fill) P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift} {S1 : S1H Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : GenC (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq)) (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- Static-envelope half of `Z_slot_extra i`. -/
def swFinal99BStep2ZslotExtra
    (R : Bool → DonF Sel)
    (δ_far : Qv.Q.S.κ → ℝ) (x₀ : Qv.Q.S.κ → ClosedD2)
    (r_u ε_post : Qv.Q.S.κ → ℝ) (Φ_l : Qv.Q.S.κ → SmoothEucDiffeo 4)
    (d_thin r_exp : Bool × S2BPuncIdx Sel → ℝ)
    (K_out_slot : Bool × S2BPuncIdx Sel → Set M)
    (i : Bool × S2BPuncIdx Sel) : Set M :=
  let l := pB Sel i.2
  (⋃ (j : Bool × S2BPuncIdx Sel) (_ : j ≠ i), K_out_slot j) ∪
  closure (swFinal99BDonThin R d_thin i \
    rCyl Qv l (x₀ l) (r_u l) ((1 + ε_post l) * (S1.ρ l).1)) ∪
  swFinal99BDonRim R r_exp i ∪
  TD R i ∪
  (K_out_slot i ∩ (swFinal99BWstr (Qv := Qv) Φ_l l ''
    {z : Euc4 | ‖(e2p z).1 - (x₀ l).1‖ ≤ (5 / 8 : ℝ) * δ_far l ∧
      (1 + ε_post l / 4) * (S1.ρ l).1 ≤ ‖(e2p z).2‖ ∧
      ‖(e2p z).2‖ ≤ (1 + ε_post l) * (S1.ρ l).1}))

lemma swFinal99B_step2_shearBump_eq_zero {R_sync R_mid s : ℝ}
    (h0 : 0 ≤ R_sync) (hlt : R_sync < R_mid) (hs0 : 0 ≤ s) (hs : s ≤ R_sync) :
    sBump R_sync R_mid s = 0 := by
  unfold swP1MidJ_02D1_shearBump; dsimp only
  apply Real.smoothTransition.zero_of_nonpos
  have hR0 : R_sync < R_sync + (R_mid - R_sync) / 4 := by linarith
  have hR1 : R_sync + (R_mid - R_sync) / 4 < R_sync + 3 * (R_mid - R_sync) / 4 := by linarith
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by nlinarith)

lemma swFinal99B_step2_p2e_dist_le (u₁ u₂ v₁ v₂ : Euc 2) :
    dist (p2e (u₁, v₁)) (p2e (u₂, v₂)) ≤ ‖u₁ - u₂‖ + ‖v₁ - v₂‖ := by
  rw [dist_eq_norm, show p2e (u₁, v₁) - p2e (u₂, v₂) = p2e (u₁ - u₂, v₁ - v₂) by
    ext k; fin_cases k <;> simp [euc2ProdToEuc4]]
  have hsq : ‖p2e (u₁ - u₂, v₁ - v₂)‖ ^ 2 = ‖u₁ - u₂‖ ^ 2 + ‖v₁ - v₂‖ ^ 2 :=
    swP1Wire03_norm_sq_euc2Prod (u₁ - u₂) (v₁ - v₂)
  nlinarith [norm_nonneg (p2e (u₁ - u₂, v₁ - v₂)), norm_nonneg (u₁ - u₂), norm_nonneg (v₁ - v₂)]

lemma swFinal99B_step2_base_eq (i : Bool × S2BPuncIdx Sel) :
    pB Sel i.2 = (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1 := by
  dsimp only [cdxAstra25_partnerBase]
  rcases (Sel.partner i.2.1 i.2.2).1 with ⟨k, ⟨j | j, h⟩⟩ <;> rfl

/-- Exact inclusion `swP1Wire03C2A0Corridor ⊆ swFinalInstB03A4_corridorPred` for all 4 cases (`A±, B±`). -/
theorem swFinal99B_step2_corridor_subset_corridorPred
    (isB isPos : Bool) {t_p lam : ℝ} (hlam0 : 0 < lam)
    (ht : if isB then -(5 / 4 : ℝ) ≤ t_p - lam / 4 ∧ t_p + lam / 4 ≤ -(3 / 4)
      else -(3 / 4 : ℝ) ≤ t_p - lam / 4 ∧ t_p + lam / 4 ≤ -(1 / 4))
    {a : Euc 2}
    (ha : a ∈ swP1Wire03C2A0Corridor isB isPos
      (swFinalSeamAB_thetaExit isB isPos t_p) (swFinalSeamAB_phiExit isB isPos t_p)) :
    swFinalInstB03A4_corridorPred isB isPos t_p lam a := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have htp_lo : if isB then -(5 / 4 : ℝ) ≤ t_p else -(3 / 4 : ℝ) ≤ t_p := by
    cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢ <;> linarith
  have htp_hi : if isB then t_p ≤ -(3 / 4 : ℝ) else t_p ≤ -(1 / 4 : ℝ) := by
    cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢ <;> linarith
  have hymid_eq :
      swP1Wire03C2A0YMid isB isPos (swFinalSeamAB_phiExit isB isPos t_p) =
        if isB then t_p else if isPos then -(3 / 2 : ℝ) else (3 / 2 : ℝ) := by
    cases isB <;> cases isPos <;>
      simp only [swP1Wire03C2A0YMid, swFinalSeamAB_phiExit, Bool.false_eq_true, ↓reduceIte]
    · split_ifs <;> linarith
    · split_ifs <;> linarith
  have hymid_abs :
      |swP1Wire03C2A0YMid isB isPos (swFinalSeamAB_phiExit isB isPos t_p)| ≤ 3 / 2 := by
    rw [hymid_eq]
    cases isB <;> cases isPos <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at htp_lo htp_hi ⊢
    · norm_num
    · norm_num
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  rcases ha with h1 | h2 | h3 | h4
  · right; right; right
    cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte, swFinalSeamAB_thetaExit] at h1 ⊢
      refine ⟨by rw [h1.1, sub_self, abs_zero]; linarith, ?_⟩
      cases isPos
      · simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        rw [hymid_eq] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1; linarith [h1.2]
      · simp only [↓reduceIte] at h1 ⊢
        rw [hymid_eq] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1; linarith [h1.2]
    · simp only [↓reduceIte, swFinalSeamAB_phiExit] at h1 ⊢
      refine ⟨by rw [h1.1, sub_self, abs_zero]; linarith, ?_⟩
      cases isPos <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;> linarith [h1.2]
  · right; right; left
    rcases h2 with ⟨hB, ha1⟩; subst hB; rw [hymid_eq] at ha1
    cases isPos <;> simp only [Bool.false_eq_true, ↓reduceIte] at ha1 <;> rw [ha1] <;> norm_num
  · right; left
    refine ⟨by rw [h3.1]; norm_num, ?_⟩
    have hmax : max |swP1Wire03C2A0YMid isB isPos (swFinalSeamAB_phiExit isB isPos t_p)| (5 / 8 : ℝ) ≤ 3 / 2 :=
      max_le hymid_abs (by norm_num)
    linarith [h3.2]
  · left; linarith

/-- Core properties of `swFinal99BStep2ZslotExtra` + reusable Whitney/LowSlot bounds (`IsClosed`,
`⊆ Z_out_env`, `hLowBand_clear`, `K_out_slot j ⊆ Z_se i`, `hOwnAbove` reduction, plus `hWstr_clear_retBase`
and `hLowSlot_u_bd` reused by `Step2ZslotExtra4D`). -/
theorem swFinal99B_step2_ZslotExtra_core_props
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
      r_u ε_post Φ_l d_thin r_exp ρ_cap K_out_slot K_out_env Z_out_env) :
    let J := Bool × S2BPuncIdx Sel
    let Z_se := swFinal99BStep2ZslotExtra (S1 := S1) (Sel := Sel) R δ_far x₀ r_u ε_post Φ_l d_thin r_exp K_out_slot
    (∀ i : J, IsClosed (Z_se i)) ∧
    (∀ i : J, Z_se i ⊆ Z_out_env) ∧
    (∀ i : J,
      let t := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
      ∀ u' ∈ Metric.closedBall (zP R i).1 (2 * ρ_cap i),
      ∀ v' : Euc 2, 1 < ‖v'‖ → ‖v'‖ ≤ 1 + ε_post t.1 / 4 →
        let y := ((Qv.Q.S.whitney t.1).extMap ∘ (Φ_l t.1).toEquiv) (p2e (u', (S1.ρ t.1).1 • v'))
        y ∉ S1.B.swarmRetainedBase S1.ρ t.1 ∧ y ∉ (S1.t t.1).torusMap t.2.1 '' MPT) ∧
    (∀ i j : J, j ≠ i → K_out_slot j ⊆ Z_se i) ∧
    (∀ (i : J) (S : Set M) (R_0 : ℝ), 1 < R_0 → R_0 < 1 + ε_post (pB Sel i.2) / 4 →
      Disjoint S (Z_se i) →
      (∀ u' ∈ Metric.closedBall (zP R i).1 (2 * ρ_cap i), ∀ v' : Euc 2,
        R_0 < ‖v'‖ → ‖v'‖ ≤ 1 + ε_post (pB Sel i.2) / 4 →
        swFinal99BWstr (Qv := Qv) Φ_l (pB Sel i.2) (p2e (u', (S1.ρ (pB Sel i.2)).1 • v')) ∉ S) →
      Disjoint S (K_out_slot i \ (swFinal99BWstr (Qv := Qv) Φ_l (pB Sel i.2) ''
        {z : Euc4 | ‖(e2p z).1 - (x₀ (pB Sel i.2)).1‖ ≤ δ₀ (pB Sel i.2) ∧
          ‖(e2p z).2‖ ≤ R_0 * (S1.ρ (pB Sel i.2)).1}))) ∧
    (∀ (l : Qv.Q.S.κ) (z : Euc4), ‖(e2p z).1 - (x₀ l).1‖ ≤ (5 / 8 : ℝ) * δ_far l →
      (S1.ρ l).1 < ‖(e2p z).2‖ → ‖(e2p z).2‖ ≤ (1 + ε_post l) * (S1.ρ l).1 →
      swFinal99BWstr (Qv := Qv) Φ_l l z ∉ S1.B.swarmRetainedBase S1.ρ l) ∧
    (∀ (j : J) (z : Euc4), ‖(e2p z).2‖ ≤ (1 + ε_post (pB Sel j.2)) * (S1.ρ (pB Sel j.2)).1 →
      ‖(e2p z).1 - ((zP R j).1 +
        sBump ((1 + ε_post (pB Sel j.2) / 2) * (S1.ρ (pB Sel j.2)).1)
          ((1 + ε_post (pB Sel j.2)) * (S1.ρ (pB Sel j.2)).1) ‖(e2p z).2‖ •
          φ_cut (pB Sel j.2) ((R j.1).num.offset j.2) (e2p z).2)‖ ≤ 2 * ρ_cap j →
      ‖(e2p z).1 - (x₀ (pB Sel j.2)).1‖ < (5 / 8 : ℝ) * δ_far (pB Sel j.2)) ∧
    (∀ j : J, swFinal99BDonRim R r_exp j ⊆ Z_res) := by
  intro J Z_se
  have hP := hQv.hP
  have hρ_le_user (l : Qv.Q.S.κ) : (S1.ρ l).1 ≤ ρ_user l := hGood.h04A.hρ l
  have hρ_eps_lt (l : Qv.Q.S.κ) : (1 + ε_post l) * (S1.ρ l).1 < δ_far l / 4 := by
    have h1 := (hEnv.hCornerParams l).2.2.2.2.2.1
    have h2 := (hEnv.hCornerParams l).2.2.2.2.2.2.1
    have h3 : (1 + ε_post l) * (S1.ρ l).1 ≤ (3 / 2 : ℝ) * ρ_user l := by nlinarith [hρ_le_user l, (S1.ρ l).2.1]
    nlinarith [hP.hδfar_bd l, hP.hLφ_pos l, hP.hρ_pos l]
  have hLφ_eps_lt (l : Qv.Q.S.κ) : L_φ l * ((1 + ε_post l) * (S1.ρ l).1) < δ_far l / 4 := by
    have h1 := (hEnv.hCornerParams l).2.2.2.2.2.1
    have h2 := (hEnv.hCornerParams l).2.2.2.2.2.2.1
    have h3 : (1 + ε_post l) * (S1.ρ l).1 ≤ (3 / 2 : ℝ) * ρ_user l := by nlinarith [hρ_le_user l, (S1.ρ l).2.1]
    nlinarith [hP.hδfar_bd l, hP.hLφ_pos l, hP.hρ_pos l, (S1.ρ l).2.1]
  have hzp_near (j : J) : ‖(zP R j).1 - (x₀ (pB Sel j.2)).1‖ < δ_far (pB Sel j.2) / 4 :=
    hQv.hz_near (pB Sel j.2) ((R j.1).num.offset_pos j.2) (hGood.h04A.hCut j)
      ((R j.1).num.offset_bd j.2) ((R j.1).num.width_pos j.2) ((R j.1).num.width_bd j.2)
      ((R j.1).torus j.2) (zP R j) (swFinal03_z_p_props R j).2.2.2.1
  have hWstr_clear_retBase (l : Qv.Q.S.κ) (z : Euc4)
      (hu : ‖(e2p z).1 - (x₀ l).1‖ ≤ (5 / 8 : ℝ) * δ_far l)
      (hv_lo : (S1.ρ l).1 < ‖(e2p z).2‖)
      (hv_hi : ‖(e2p z).2‖ ≤ (1 + ε_post l) * (S1.ρ l).1) :
      swFinal99BWstr (Qv := Qv) Φ_l l z ∉ S1.B.swarmRetainedBase S1.ρ l := by
    have hC := hEnv.hCornerParams l
    have hΦ_eq : (Φ_l l).toEquiv z = p2e ((e2p z).1 + (a_k l (e2p z).2 - (x₀ l).1), (e2p z).2) := by
      conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
      exact hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (e2p z).1 (e2p z).2 (by linarith [(hQv.hClamp l).1, hP.hδfar_pos l]) hv_hi
    have hak : ‖a_k l (e2p z).2 - (x₀ l).1‖ ≤ δ_far l / 8 :=
      (hC.2.2.2.2.2.2.2.2.2.2.2.1 (e2p z).2 hv_hi).trans (min_le_right _ _)
    have hdist : dist ((Φ_l l).toEquiv z) (p2e ((x₀ l).1, 0)) < δ_W l := by
      rw [hΦ_eq]
      have h1 := swFinal99B_step2_p2e_dist_le ((e2p z).1 + (a_k l (e2p z).2 - (x₀ l).1)) (x₀ l).1 (e2p z).2 0
      have h2 : ‖(e2p z).1 + (a_k l (e2p z).2 - (x₀ l).1) - (x₀ l).1‖ ≤ (3 / 4 : ℝ) * δ_far l := by
        rw [show (e2p z).1 + (a_k l (e2p z).2 - (x₀ l).1) - (x₀ l).1 =
            ((e2p z).1 - (x₀ l).1) + (a_k l (e2p z).2 - (x₀ l).1) by abel]
        linarith [norm_add_le ((e2p z).1 - (x₀ l).1) (a_k l (e2p z).2 - (x₀ l).1)]
      have h3 : ‖(e2p z).2 - (0 : Euc 2)‖ < δ_far l / 4 := by
        rw [sub_zero]; exact lt_of_le_of_lt hv_hi (hρ_eps_lt l)
      linarith [hP.hδfar_le l]
    exact hQv.hRetBase_clear l S1 (hρ_le_user l) ((Φ_l l).toEquiv z) hdist
      (by rw [hΦ_eq, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv_lo)
  have hLowSlot_u_bd (j : J) (z : Euc4)
      (hv : ‖(e2p z).2‖ ≤ (1 + ε_post (pB Sel j.2)) * (S1.ρ (pB Sel j.2)).1)
      (hu : ‖(e2p z).1 - ((zP R j).1 +
        sBump ((1 + ε_post (pB Sel j.2) / 2) * (S1.ρ (pB Sel j.2)).1)
          ((1 + ε_post (pB Sel j.2)) * (S1.ρ (pB Sel j.2)).1) ‖(e2p z).2‖ •
          φ_cut (pB Sel j.2) ((R j.1).num.offset j.2) (e2p z).2)‖ ≤ 2 * ρ_cap j) :
      ‖(e2p z).1 - (x₀ (pB Sel j.2)).1‖ < (5 / 8 : ℝ) * δ_far (pB Sel j.2) := by
    let l := pB Sel j.2
    have hρc : ρ_cap j ≤ δ_far l / 16 := (hEnv.hSlotParams j).2.2.2.2.2.2.1
    have hα_mem : (R j.1).num.offset j.2 ∈ Metric.ball (0 : ℝ) (α_cut l) := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ((R j.1).num.offset_pos j.2)]
      exact lt_of_le_of_lt (hGood.h04A.hCut j) (hP.hcut_lt_αcut l)
    have hv1 : (e2p z).2 ∈ Metric.closedBall (0 : Euc 2) 1 :=
      mem_closedBall_zero_iff.mpr (by linarith [(hEnv.hCornerParams l).2.2.2.1, (hEnv.hCornerParams l).2.2.2.2.2.2.2.1])
    have hφ_bd := (hQv.hClamp l).2.2.2.2.2.1 _ hα_mem _ hv1
    have hsb := swP1MidJ_02D1_shearBump_mem_Icc
      ((1 + ε_post l / 2) * (S1.ρ l).1) ((1 + ε_post l) * (S1.ρ l).1) ‖(e2p z).2‖
    have hsh_bd : ‖sBump ((1 + ε_post l / 2) * (S1.ρ l).1) ((1 + ε_post l) * (S1.ρ l).1) ‖(e2p z).2‖ •
        φ_cut l ((R j.1).num.offset j.2) (e2p z).2‖ < δ_far l / 4 := by
      rw [norm_smul, Real.norm_of_nonneg hsb.1]
      have h1 := mul_le_mul hsb.2 hφ_bd (norm_nonneg _) zero_le_one
      have h2 := mul_le_mul_of_nonneg_left hv (hP.hLφ_pos l).le
      linarith [hLφ_eps_lt l]
    have htri1 := norm_add_le
      ((e2p z).1 - ((zP R j).1 + sBump ((1 + ε_post l / 2) * (S1.ρ l).1) ((1 + ε_post l) * (S1.ρ l).1) ‖(e2p z).2‖ •
        φ_cut l ((R j.1).num.offset j.2) (e2p z).2))
      (((zP R j).1 - (x₀ l).1) + sBump ((1 + ε_post l / 2) * (S1.ρ l).1) ((1 + ε_post l) * (S1.ρ l).1) ‖(e2p z).2‖ •
        φ_cut l ((R j.1).num.offset j.2) (e2p z).2)
    rw [show (e2p z).1 - ((zP R j).1 + sBump ((1 + ε_post l / 2) * (S1.ρ l).1) ((1 + ε_post l) * (S1.ρ l).1) ‖(e2p z).2‖ •
        φ_cut l ((R j.1).num.offset j.2) (e2p z).2) +
      (((zP R j).1 - (x₀ l).1) + sBump ((1 + ε_post l / 2) * (S1.ρ l).1) ((1 + ε_post l) * (S1.ρ l).1) ‖(e2p z).2‖ •
        φ_cut l ((R j.1).num.offset j.2) (e2p z).2) = (e2p z).1 - (x₀ l).1 by abel] at htri1
    have htri2 := norm_add_le ((zP R j).1 - (x₀ l).1)
      (sBump ((1 + ε_post l / 2) * (S1.ρ l).1) ((1 + ε_post l) * (S1.ρ l).1) ‖(e2p z).2‖ •
        φ_cut l ((R j.1).num.offset j.2) (e2p z).2)
    linarith [hzp_near j]
  have hHdon_cont (i : J) : ContinuousOn
      ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
      {w : Euc4 | ‖(e2p w).1‖ ≤ 1 / 4 ∧ ‖(e2p w).2‖ ≤ 1} := by
    have hcm : ContinuousOn torusChordMap {w : Euc4 | ‖(e2p w).1‖ ≤ 1 / 4 ∧ ‖(e2p w).2‖ ≤ 1} :=
      contDiffOn_torusChordMap.continuousOn.mono fun w hw => by show ‖(e2p w).1‖ < 2; linarith [hw.1]
    have hsc : ContinuousOn (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) swarmFullThickTorus4D :=
      (((R i.1).torus i.2).htor_cd.continuousOn.mono ((R i.1).torus i.2).htor_dom_full).comp
        ((contDiffOn_torusNormalScale (1 / 2)).continuousOn.mono fun _ hx => (swarmFullThickTorus4D_subset_openDom hx).1)
        fun _ ⟨θ, φ, v, hθ, hφ, hv, hEq⟩ => by
          subst hEq; rw [torusNormalScale_torusThickMap hθ hφ hv]
          exact ⟨θ, φ, (1 / 2 : ℝ) • v, hθ, hφ, by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; nlinarith [norm_nonneg v], rfl⟩
    exact hsc.comp hcm fun w hw => by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod w]
      exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (hw.1.trans (by norm_num)) hw.2
  have hRim_cpt (i : J) : IsCompact (swFinal99BDonRim R r_exp i) := by
    have hcl : IsClosed {w : Euc4 | r_exp i ≤ ‖(e2p w).1‖ ∧ ‖(e2p w).1‖ ≤ 1 / 4 ∧ ‖(e2p w).2‖ ≤ 1} :=
      (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))
    exact ((by simpa using swOutEnv_isCompact_eucBox 0 (1 / 4) 1 :
        IsCompact {w : Euc4 | ‖(e2p w).1‖ ≤ 1 / 4 ∧ ‖(e2p w).2‖ ≤ 1}).of_isClosed_subset hcl
      fun _ hw => ⟨hw.2.1, hw.2.2⟩).image_of_continuousOn ((hHdon_cont i).mono fun _ hw => ⟨hw.2.1, hw.2.2⟩)
  have hRim_sub_Zres (i : J) : swFinal99BDonRim R r_exp i ⊆ Z_res := by
    rintro _ ⟨w, ⟨hlo, hq, hv⟩, rfl⟩; dsimp only [Function.comp_apply]
    rw [swOutEnv_scale_torusChordMap (hq.trans (by norm_num)) hv]
    refine hGood.h04A.hCont (pB Sel i.2) false ((R i.1).num.offset_pos i.2) ((R i.1).num.offset_le i.2)
      ((R i.1).num.width_pos i.2) ((R i.1).num.width_le i.2) ((R i.1).num.offset_bd i.2)
      ((R i.1).num.width_bd i.2) ((R i.1).torus i.2) ?_ ?_ ?_
    · rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      linarith [(hEnv.hSlotParams i).2.2.2.1, hP.hr_eq (pB Sel i.2), hP.hrunell_pos (pB Sel i.2)]
    · rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
    · rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num)]; nlinarith [norm_nonneg (e2p w).2]
  refine ⟨?_, ?_, ?_, ?_, ?_, hWstr_clear_retBase, hLowSlot_u_bd, hRim_sub_Zres⟩
  · -- (1) `IsClosed (Z_se i)`
    intro i
    let l := pB Sel i.2
    have hOth_cl : IsClosed (⋃ (j : J) (_ : j ≠ i), K_out_slot j) := by
      rw [show (⋃ (j : J) (_ : j ≠ i), K_out_slot j) = ⋃ j : {j : J // j ≠ i}, K_out_slot j.1 by ext x; simp]
      exact ((hEnv.hKenv_lf.subset hEnv.hKslot_sub_Kenv).comp_injective Subtype.val_injective).isClosed_iUnion
        fun j => (hEnv.hKslot_cpt j.1).isClosed
    have hBox_cpt : IsCompact (swFinal99BWstr (Qv := Qv) Φ_l l ''
        {z : Euc4 | ‖(e2p z).1 - (x₀ l).1‖ ≤ (5 / 8 : ℝ) * δ_far l ∧
          (1 + ε_post l / 4) * (S1.ρ l).1 ≤ ‖(e2p z).2‖ ∧
          ‖(e2p z).2‖ ≤ (1 + ε_post l) * (S1.ρ l).1}) := by
      have hcl : IsClosed {z : Euc4 | ‖(e2p z).1 - (x₀ l).1‖ ≤ (5 / 8 : ℝ) * δ_far l ∧
          (1 + ε_post l / 4) * (S1.ρ l).1 ≤ ‖(e2p z).2‖ ∧
          ‖(e2p z).2‖ ≤ (1 + ε_post l) * (S1.ρ l).1} :=
        (isClosed_le (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
          ((isClosed_le continuous_const euc4SndCLM.continuous.norm).inter
            (isClosed_le euc4SndCLM.continuous.norm continuous_const))
      exact ((swOutEnv_isCompact_eucBox (x₀ l).1 ((5 / 8 : ℝ) * δ_far l) ((1 + ε_post l) * (S1.ρ l).1)).of_isClosed_subset
        hcl fun _ hz => ⟨hz.1, hz.2.2⟩).image ((Qv.Q.S.whitney l).contMDiff_extMap.continuous.comp (Φ_l l).contDiff_toFun.continuous)
    exact (((hOth_cl.union isClosed_closure).union (hRim_cpt i).isClosed).union
      (swFinalRoom01_isClosed_thinDonor R i)).union ((hEnv.hKslot_cpt i).isClosed.inter hBox_cpt.isClosed)
  · -- (2) `Z_se i ⊆ Z_out_env`
    intro i
    have hKsub (j : J) : K_out_slot j ⊆ Z_out_env := (hEnv.hKslot_sub_Kenv j).trans (hEnv.hK_sub_Z j)
    have hKi := (hEnv.hKslot_eq i).symm.subset.trans (hKsub i)
    refine union_subset (union_subset (union_subset (union_subset (iUnion₂_subset fun j _ => hKsub j) ?_) ?_) ?_) ?_
    · exact (subset_union_right.trans subset_union_left |>.trans subset_union_left).trans hKi
    · exact (subset_union_right.trans subset_union_left).trans hKi
    · exact subset_union_right.trans hKi
    · exact inter_subset_left.trans (hKsub i)
  · -- (3) `hLowBand_clear`
    intro i t u' hu' v' hv_gt hv_le y
    have ht1 : pB Sel i.2 = t.1 := swFinal99B_step2_base_eq i
    have hρt0 : 0 < (S1.ρ t.1).1 := (S1.ρ t.1).2.1
    have hε0 : 0 < ε_post t.1 := (hEnv.hCornerParams t.1).2.2.2.2.2.1
    have hv_norm : ‖(S1.ρ t.1).1 • v'‖ = (S1.ρ t.1).1 * ‖v'‖ := by
      rw [norm_smul, Real.norm_of_nonneg hρt0.le]
    have hv_lo : (S1.ρ t.1).1 < ‖(S1.ρ t.1).1 • v'‖ := by rw [hv_norm]; nlinarith
    have hv_hi : ‖(S1.ρ t.1).1 • v'‖ ≤ (1 + ε_post t.1) * (S1.ρ t.1).1 := by rw [hv_norm]; nlinarith
    have hu_far : ‖u' - (x₀ t.1).1‖ ≤ (5 / 8 : ℝ) * δ_far t.1 := by
      have h1 : ‖u' - (zP R i).1‖ ≤ 2 * ρ_cap i := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu'
      have htri := norm_add_le (u' - (zP R i).1) ((zP R i).1 - (x₀ t.1).1)
      rw [sub_add_sub_cancel] at htri
      have h2 := hzp_near i; rw [ht1] at h2
      have h3 := (hEnv.hSlotParams i).2.2.2.2.2.2.1; rw [ht1] at h3
      linarith [hP.hδfar_pos t.1]
    refine ⟨?_, ?_⟩
    · exact hWstr_clear_retBase t.1 (p2e (u', (S1.ρ t.1).1 • v'))
        (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu_far)
        (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hv_lo)
        (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hv_hi)
    · have hsb0 : sBump ((1 + ε_post t.1 / 2) * (S1.ρ t.1).1) ((1 + ε_post t.1) * (S1.ρ t.1).1)
          ‖(S1.ρ t.1).1 • v'‖ = 0 :=
        swFinal99B_step2_shearBump_eq_zero (by nlinarith) (by nlinarith) (norm_nonneg _) (by rw [hv_norm]; nlinarith)
      have hyLow : y ∈ swFinal99BLowSlot R ε_post φ_cut Φ_l ρ_cap i := by
        dsimp only [swFinal99BLowSlot]; rw [ht1]
        refine ⟨p2e (u', (S1.ρ t.1).1 • v'), ?_, rfl⟩
        change ‖(e2p (p2e (u', (S1.ρ t.1).1 • v'))).2‖ ≤ (1 + ε_post t.1) * (S1.ρ t.1).1 ∧ _
        simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hsb0, zero_smul, add_zero]
        exact ⟨hv_hi, by simpa [Metric.mem_closedBall, dist_eq_norm] using hu'⟩
      have hyZ : y ∈ Z_out_env := by
        refine hEnv.hK_sub_Z i (hEnv.hKslot_sub_Kenv i ?_)
        rw [hEnv.hKslot_eq i]; exact Or.inl (Or.inl (Or.inl hyLow))
      exact Set.disjoint_left.mp (hEnv.hStage1Tori t.1 t.2.1) hyZ
  · -- (4) `j ≠ i → K_out_slot j ⊆ Z_se i`
    intro i j hji
    exact ((subset_iUnion₂ (s := fun j _ => K_out_slot j) j hji).trans subset_union_left).trans
      (subset_union_left.trans (subset_union_left.trans subset_union_left))
  · -- (5) `hOwnAbove` reduction
    intro i S R_0 hR0_gt1 hR0_lt hDisj_Zse hCeil
    let l := pB Sel i.2
    rw [Set.disjoint_left]
    rintro y hyS ⟨hyK, hyNot⟩
    rw [hEnv.hKslot_eq i] at hyK
    rcases hyK with ((hyLow | hyDon) | hyRim) | hyTD
    · rcases hyLow with ⟨z, ⟨hv_hi, hu_bd⟩, rfl⟩
      have hu_far : ‖(e2p z).1 - (x₀ l).1‖ < (5 / 8 : ℝ) * δ_far l := hLowSlot_u_bd i z hv_hi hu_bd
      have hu_δ0 : ‖(e2p z).1 - (x₀ l).1‖ ≤ δ₀ l := by linarith [(hQv.hClamp l).1, hP.hδfar_pos l]
      have hv_gt : R_0 * (S1.ρ l).1 < ‖(e2p z).2‖ := by
        by_contra hle; exact hyNot ⟨z, ⟨hu_δ0, le_of_not_gt hle⟩, rfl⟩
      by_cases hv_mid : ‖(e2p z).2‖ ≤ (1 + ε_post l / 4) * (S1.ρ l).1
      · have hε0 : 0 < ε_post l := (hEnv.hCornerParams l).2.2.2.2.2.1
        have hρ0 : 0 < (S1.ρ l).1 := (S1.ρ l).2.1
        have hsb0 : sBump ((1 + ε_post l / 2) * (S1.ρ l).1) ((1 + ε_post l) * (S1.ρ l).1) ‖(e2p z).2‖ = 0 :=
          swFinal99B_step2_shearBump_eq_zero (by nlinarith) (by nlinarith) (norm_nonneg _) (by nlinarith)
        rw [hsb0, zero_smul, add_zero] at hu_bd
        let v' : Euc 2 := ((S1.ρ l).1)⁻¹ • (e2p z).2
        have hv'_gt : R_0 < ‖v'‖ := by
          dsimp only [v']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le)]
          exact (lt_inv_mul_iff₀ hρ0).mpr (by linarith)
        have hv'_le : ‖v'‖ ≤ 1 + ε_post l / 4 := by
          dsimp only [v']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le)]
          exact (inv_mul_le_iff₀ hρ0).mpr (by linarith)
        have hv_eq : (S1.ρ l).1 • v' = (e2p z).2 := by
          dsimp only [v']; rw [smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul]
        have hNot := hCeil (e2p z).1 (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu_bd) v' hv'_gt hv'_le
        rw [hv_eq, euc2ProdToEuc4_euc4ToEuc2Prod] at hNot
        exact hNot hyS
      · have hv_ge : (1 + ε_post l / 4) * (S1.ρ l).1 ≤ ‖(e2p z).2‖ := le_of_not_ge hv_mid
        have hyK_i : swFinal99BWstr (Qv := Qv) Φ_l l z ∈ K_out_slot i := by
          rw [hEnv.hKslot_eq i]; exact Or.inl (Or.inl (Or.inl ⟨z, ⟨hv_hi, hu_bd⟩, rfl⟩))
        exact Set.disjoint_left.mp hDisj_Zse hyS (Or.inr ⟨hyK_i, ⟨z, ⟨hu_far.le, hv_ge, hv_hi⟩, rfl⟩⟩)
    · exact Set.disjoint_left.mp hDisj_Zse hyS (Or.inl (Or.inl (Or.inl (Or.inr hyDon))))
    · exact Set.disjoint_left.mp hDisj_Zse hyS (Or.inl (Or.inl (Or.inr hyRim)))
    · exact Set.disjoint_left.mp hDisj_Zse hyS (Or.inl (Or.inr hyTD))

end Step2ZslotExtraA

#print axioms Poincare4DModern.Core.swFinal99B_step2_corridor_subset_corridorPred
#print axioms Poincare4DModern.Core.swFinal99B_step2_ZslotExtra_core_props

end Poincare4DModern.Core
