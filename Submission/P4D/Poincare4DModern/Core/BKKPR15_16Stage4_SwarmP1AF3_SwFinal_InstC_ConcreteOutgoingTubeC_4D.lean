/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_ConcreteOutgoingTubeC1_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99A_ChainDAGToHP1Av34D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Group C (`SwFinal_InstC`, Part C): 6-Field `SwFinal99AStep3OutAndCrossPack` Master Combiner
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_ConcreteOutgoingTubeC_4D`)

Strictly `≤ 30 KB` Part C of `SwFinal_InstC_ConcreteOutgoingTube4D` (imports Part C1):
- `swFinalInstC_step3Pack_of_rawIn_and_4zoneOut`: closes all 6 fields of `SwFinal99AStep3OutAndCrossPack`
  (`hInstB` 10 fields, `hInstC` 9 fields, `hOut_sub_Zenv`, `hSeam`, `hIn_open_ownOut`, `hIn_otherOut`).
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private swInstCross_isClosed_basePunc swInstCross_isClosed_thinDonor
  swInstCross_norm_sub_z0 swInstCross_locallyFinite_union from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstCross_ConcreteCrossPack4D

section Step3Combiner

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
  {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
  {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
    SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
  {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
    SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
  {b_clif : Qv.Q.S.κ → ℝ}

local notation "I_par" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
local notation "J_don" => Bool × S2BPuncIdx Sel

/-- **Master Step 3 Combiner (`swFinalInstC_step3Pack_of_rawIn_and_4zoneOut`)**:
Takes any straightened raw incoming tubes `A_in₀` (matching `SwFinal99BStep2RawInPack`), any static
envelope `(K_out_slot, K_out_env, Z_out_env)`, and any 4-zone straightened outgoing family `A_out₀`,
and closes ALL 6 fields of `SwFinal99AStep3OutAndCrossPack` (`hInstB`, `hInstC`, `hOut_sub_Zenv`,
`hSeam`, `hIn_open_ownOut`, `hIn_otherOut`). -/
theorem swFinalInstC_step3Pack_of_rawIn_and_4zoneOut
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif)
    (x₀ : Qv.Q.S.κ → ClosedD2) (δ₀ δ_W δ_far ε_post R_mid c_z L_αv : Qv.Q.S.κ → ℝ)
    (Φ_l : Qv.Q.S.κ → SmoothEucDiffeo 4) (φ_str : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2) (σ : Qv.Q.S.κ → ℝ → ℝ)
    (K_out_slot K_out_env : J_don → Set M) (Z_out_env : Set M)
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2) (δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ)
    (flipW_eff b_pole b_u : J_don → Bool) (ρ_0 R_0 r_u_ceil δ_ceil : J_don → ℝ) (A_in₀ : J_don → Cdx25B2RegularAnnulus M)
    (R_hi r_u_c R_max_c ρ_w d_thin r_exp : J_don → ℝ) (b_q₀ b_w₀ : J_don → Bool) (A_out₀ : J_don → Cdx25B2RegularAnnulus M)
    (hK_sub_Z : ∀ i, K_out_env i ⊆ Z_out_env) (hKslot_sub_Kenv : ∀ i, K_out_slot i ⊆ K_out_env i)
    (hKslot_pw : Pairwise (Disjoint on K_out_slot))
    (hBase_lf : LocallyFinite (swFinalBasePunc C u δ)) (hBase_clear_Zout : ∀ x, Disjoint (swFinalBasePunc C u δ x) Z_out_env)
    (hB₀ : SwFinalInstBPack sep Sel R CA_ext CB_ext C u δ A_in₀)
    (hρ0_pos : ∀ i, 0 < ρ_0 i) (hR0_gt1 : ∀ i, 1 < R_0 i) (hR_lt : ∀ i, R_0 i < R_hi i)
    (hρw_pos : ∀ i, 0 < ρ_w i) (hρw_le : ∀ i, ρ_w i ≤ ρ_0 i)
    (hr_uc_gt : ∀ i, ρ_0 i < r_u_c i) (hr_uc_le : ∀ i, r_u_c i ≤ r_u_ceil i)
    (hRmc_gt : ∀ i, R_hi i * (S1.ρ (swInstC_base (Sel := Sel) i)).1 < R_max_c i)
    (hRmc_le : ∀ i, R_max_c i ≤ (R_0 i + δ_ceil i) * (S1.ρ (swInstC_base (Sel := Sel) i)).1)
    (hIn₀_poleRim : ∀ (i : J_don) (q : attachingRegion), let l := swInstC_base (Sel := Sel) i
      (A_in₀ i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = ((Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv)
        (euc2ProdToEuc4 ((swFinal03_z_p R i).1 + ρ_0 i • tgReflY2D (flipW_eff i) (tgReflX2D (b_pole i) q.1.2.1),
          (R_0 i * (S1.ρ l).1) • tgReflX2D (b_u i) q.1.1.1)))
    (hIn₀_cylCeiling : ∀ i : J_don, let l := swInstC_base (Sel := Sel) i
      ∀ u' ∈ Metric.closedBall (swFinal03_z_p R i).1 (r_u_ceil i), ∀ v' : Euc 2, R_0 i < ‖v'‖ → ‖v'‖ ≤ R_0 i + δ_ceil i →
        ((Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv) (euc2ProdToEuc4 (u', (S1.ρ l).1 • v')) ∉ (A_in₀ i).F '' cdx25B_annulus)
    (hIn₀_disj_otherKslot : ∀ i j, j ≠ i → Disjoint ((A_in₀ i).F '' cdx25B_annulus) (K_out_slot j))
    (hIn₀_disj_ownAbove : ∀ i : J_don, let l := swInstC_base (Sel := Sel) i
      Disjoint ((A_in₀ i).F '' cdx25B_annulus) (K_out_slot i \ (((Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv) ''
        {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - (x₀ l).1‖ ≤ δ₀ l ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_0 i * (S1.ρ l).1})))
    (hcz0 : ∀ l, 0 < c_z l) (hL0 : ∀ l, 0 ≤ L_αv l) (hδ_le : ∀ l, δ_far l ≤ δ_W l ∧ δ_W l ≤ 2 * δ₀ l)
    (hΦ_snd : ∀ l (z : Euc4), (euc4ToEuc2Prod ((Φ_l l).toEquiv z)).2 = (euc4ToEuc2Prod z).2)
    (hInjW : ∀ l, Set.InjOn (Qv.Q.S.whitney l).extMap (Metric.ball (euc2ProdToEuc4 ((x₀ l).1, 0)) (δ_W l)))
    (hRmid_bd : ∀ l, (S1.ρ l).1 < R_mid l ∧ R_mid l ≤ (1 + ε_post l) * (S1.ρ l).1 ∧ R_mid l ≤ 1)
    (hLR : ∀ l, L_αv l * R_mid l < c_z l / 4) (hσ : ∀ l t, 0 ≤ σ l t ∧ σ l t ≤ 1)
    (hφ_lip : ∀ l (i j : J_don) (v : Euc 2), swInstC_base (Sel := Sel) i = l → swInstC_base (Sel := Sel) j = l → ‖v‖ ≤ 1 →
      ‖φ_str l ((R i.1).num.offset i.2) v - φ_str l ((R j.1).num.offset j.2) v‖ ≤
        L_αv l * |(R i.1).num.offset i.2 - (R j.1).num.offset j.2| * ‖v‖)
    (hRetGuard : ∀ l (z : Euc4), z ∈ Metric.ball (euc2ProdToEuc4 ((x₀ l).1, 0)) (δ_W l) →
      (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ → (Qv.Q.S.whitney l).extMap z ∉ S1.B.swarmRetainedBase S1.ρ l)
    (hCyl_clear : ∀ l, ∀ u' ∈ Metric.closedBall (x₀ l).1 (2 * δ₀ l), ∀ v : Euc 2,
      (S1.ρ l).1 < ‖v‖ → ‖v‖ ≤ (1 + ε_post l) * (S1.ρ l).1 →
      let y := (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u', v))
      y ∈ interior (S1.B.N l) ∧ (∀ i : J_don, swInstC_base (Sel := Sel) i = l → y ∈ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i)) ∧
      y ∉ swFinalTopAll CA_ext CB_ext ∧ y ∉ (⋃ x : I_par, Set.range (G.C x).disc.core) ∧
      (∀ j : J_don, y ∉ swFinalThinDonor R j) ∧ (∀ j : J_don, swInstC_base (Sel := Sel) j ≠ l → y ∉ swFinalE1FullDonor R j) ∧
      (∀ j : J_don, swInstC_base (Sel := Sel) j = l → y ∉ swGroupCReserveCollar ((R j.1).torus j.2) (r_res l)) ∧
      (y ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l → ∀ x : I_par, y ∉ swFinalSlotObs sep x))
    (hSep_ij : ∀ i j : J_don, swInstC_base (Sel := Sel) i = swInstC_base (Sel := Sel) j →
      c_z (swInstC_base (Sel := Sel) i) * |(R i.1).num.offset i.2 - (R j.1).num.offset j.2| ≤
        ‖(swFinal03_z_p R i).1 - (swFinal03_z_p R j).1‖)
    (hρw_ij : ∀ i j : J_don, i ≠ j → swInstC_base (Sel := Sel) i = swInstC_base (Sel := Sel) j →
      2 * ρ_w i + 2 * ρ_w j < (c_z (swInstC_base (Sel := Sel) i) / 2) * |(R i.1).num.offset i.2 - (R j.1).num.offset j.2|)
    (hd_props : ∀ i : J_don, 0 < d_thin i ∧ d_thin i ≤ 1 / 2 ∧ d_thin i / 2 < b_clif (swInstC_base (Sel := Sel) i))
    (hr_props : ∀ i : J_don, r_res (swInstC_base (Sel := Sel) i) ≤ r_exp i ∧ r_exp i < 1 / 4 ∧
      ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g),
        Disjoint (swGroupCReserveCollar ((R i.1).torus i.2) (r_exp i)) ((S1.t k).torusMap j '' modelPuncturedTorus4D))
    (hOut₀_in : ∀ (i : J_don) (q : attachingRegion), let l := swInstC_base (Sel := Sel) i
      (A_out₀ i).F (handleToEuc4 q.1) = ((Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv)
        (euc2ProdToEuc4 ((swFinal03_z_p R i).1 + ρ_w i • tgReflY2D (flipW_eff i) (tgReflX2D (b_pole i) q.1.2.1),
          (R_hi i * (S1.ρ l).1) • q.1.1.1)))
    (hOut₀_rim : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
      (A_out₀ (swFinalGroupF_slot Sel x j)).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((((R (swFinalGroupF_slot Sel x j).1).torus (swFinalGroupF_slot Sel x j).2).torusMap ∘
          torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q₀ (swFinalGroupF_slot Sel x j)) q.1.1.1,
            tgReflX2D (b_w₀ (swFinalGroupF_slot Sel x j)) q.1.2.1)))
    (hOut₀_ownD : ∀ i : J_don, Disjoint ((A_out₀ i).F '' cdx25B_openAnnulus) (swFinalThinDonor R i))
    (hOut₀_4zone : ∀ i : J_don, ∀ y ∈ (A_out₀ i).F '' cdx25B_annulus,
      let l := swInstC_base (Sel := Sel) i; let W_str := (Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv
      let H_don := (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap
      (∃ u' v : Euc 2, (Φ_l l).toEquiv (euc2ProdToEuc4 ((swFinal03_z_p R i).1 + u', v)) ∈ Metric.ball (euc2ProdToEuc4 ((x₀ l).1, 0)) (δ_far l) ∧
        (S1.ρ l).1 < ‖v‖ ∧ ‖v‖ ≤ R_mid l ∧ ‖u' - σ l ‖v‖ • φ_str l ((R i.1).num.offset i.2) v‖ ≤ 2 * ρ_w i ∧
        y = W_str (euc2ProdToEuc4 ((swFinal03_z_p R i).1 + u', v)) ∧ y ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l) ∨
      ((∃ u' v : Euc 2, (Φ_l l).toEquiv (euc2ProdToEuc4 (u', v)) ∈ Metric.ball (euc2ProdToEuc4 ((x₀ l).1, 0)) (δ_W l) ∧
        R_mid l < ‖v‖ ∧ y = W_str (euc2ProdToEuc4 (u', v))) ∧
        y ∈ H_don '' {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ < d_thin i}) ∨
      y ∈ H_don '' {w : Euc4 | r_res l ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ r_exp i ∧ ‖(euc4ToEuc2Prod w).2‖ < d_thin i} ∨
      y ∈ H_don '' {w : Euc4 | r_exp i ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1})
    (hOut₀_sub_Kslot : ∀ i, (A_out₀ i).F '' cdx25B_annulus ⊆ K_out_slot i)
    (hOut₀_disj_ownLow : ∀ i : J_don, let l := swInstC_base (Sel := Sel) i
      Disjoint ((A_out₀ i).F '' cdx25B_annulus) (((Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv) ''
        {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - (x₀ l).1‖ ≤ δ₀ l ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_0 i * (S1.ρ l).1}))
    (hOut₀_below_Rin : ∀ i : J_don, let l := swInstC_base (Sel := Sel) i
      ∀ z ∈ swFinalInstCross_cyl (swFinal03_z_p R i).1 (r_u_c i) (R_max_c i),
        ‖(euc4ToEuc2Prod z).2‖ < R_hi i * (S1.ρ l).1 →
          ((Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv) z ∉ (A_out₀ i).F '' cdx25B_annulus)
    (hCyl_ballW : ∀ i : J_don, let l := swInstC_base (Sel := Sel) i
      ∀ z ∈ swFinalInstCross_cyl (swFinal03_z_p R i).1 (r_u_c i) (R_max_c i),
        (Φ_l l).toEquiv z ∈ Metric.ball (euc2ProdToEuc4 ((x₀ l).1, 0)) (δ_W l) ∧
        ‖(euc4ToEuc2Prod ((Φ_l l).toEquiv z)).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod ((Φ_l l).toEquiv z)).2‖ ≤ 1)
    (hShell_sub_Kslot : ∀ i : J_don, let l := swInstC_base (Sel := Sel) i
      ((Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv) ''
        {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - (swFinal03_z_p R i).1‖ ≤ ρ_0 i ∧
          R_0 i * (S1.ρ l).1 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_hi i * (S1.ρ l).1} ⊆ K_out_slot i)
    (hShell_in_Uslot : ∀ i : J_don, let l := swInstC_base (Sel := Sel) i
      ((Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv) ''
        {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - (swFinal03_z_p R i).1‖ ≤ ρ_0 i ∧
          R_0 i * (S1.ρ l).1 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_hi i * (S1.ρ l).1} ⊆
        swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i)
    (hShell_disj_thinD : ∀ i j : J_don, let l := swInstC_base (Sel := Sel) i
      Disjoint (((Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv) ''
        {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - (swFinal03_z_p R i).1‖ ≤ ρ_0 i ∧
          R_0 i * (S1.ρ l).1 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_hi i * (S1.ρ l).1})
        (swFinalThinDonor R j)) :
    ∃ (b_q b_w : J_don → Bool) (A_in A_out : J_don → Cdx25B2RegularAnnulus M),
      SwFinal99AStep3OutAndCrossPack sep Sel R CA_ext CB_ext Z_out_env C u δ b_q b_w A_in A_out := by
  classical
  obtain ⟨_, hC₀, _⟩ := swFinalInstC_instCPack_and_hOutSub_of_4zone hFull hGood x₀ δ₀ δ_W δ_far ε_post R_mid c_z L_αv
    Φ_l φ_str σ hcz0 hL0 hδ_le hΦ_snd hInjW hRmid_bd hLR hσ hφ_lip hRetGuard hCyl_clear
    (swFinal03_z_p R) ρ_w d_thin r_exp b_q₀ b_w₀ A_out₀ hSep_ij hρw_ij hd_props hr_props hOut₀_rim hOut₀_ownD hOut₀_4zone
  let K_cyl (i : J_don) : Set M := let l := swInstC_base (Sel := Sel) i
    ((Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv) ''
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - (swFinal03_z_p R i).1‖ ≤ ρ_0 i ∧
        R_0 i * (S1.ρ l).1 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_hi i * (S1.ρ l).1}
  have hK_cl (i : J_don) : IsClosed (K_cyl i) := by
    let l := swInstC_base (Sel := Sel) i
    let S : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - (swFinal03_z_p R i).1‖ ≤ ρ_0 i ∧
      R_0 i * (S1.ρ l).1 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_hi i * (S1.ρ l).1}
    have hS_cl : IsClosed S :=
      (isClosed_le (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
        ((isClosed_le continuous_const euc4SndCLM.continuous.norm).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))
    have hS_sub : S ⊆ Metric.closedBall (euc2ProdToEuc4 ((swFinal03_z_p R i).1, 0)) (ρ_0 i + R_hi i * (S1.ρ l).1) :=
      fun z hz => by rw [Metric.mem_closedBall, dist_eq_norm]; linarith [swInstCross_norm_sub_z0 (swFinal03_z_p R i).1 z, hz.1, hz.2.2]
    exact (((isCompact_closedBall _ _).of_isClosed_subset hS_cl hS_sub).image
      ((Qv.Q.S.whitney l).contMDiff_extMap.continuous.comp (Φ_l l).contDiff_toFun.continuous)).isClosed
  have hK_pw : Pairwise (Disjoint on K_cyl) := fun i j hij => (hKslot_pw hij).mono (hShell_sub_Kslot i) (hShell_sub_Kslot j)
  have hK_lf : LocallyFinite K_cyl :=
    (swFinalRoom01_ownerN_br_lf Sel R).subset fun i =>
      (hShell_in_Uslot i).trans (swFinalRoom01_U_slot_req_props hFull hGood.h04A i).2.1
  let AllBase : Set M := ⋃ x : SwFinalGroupFPosIdx Sel, swFinalBasePunc C u δ x
  let AllThinD : Set M := ⋃ j : J_don, swFinalThinDonor R j
  let ForIn (i : J_don) : Set M := ⋃ j : {j : J_don // j ≠ i}, (A_in₀ j.1).F '' cdx25B_annulus
  let ForOut (i : J_don) : Set M := ⋃ j : {j : J_don // j ≠ i}, (A_out₀ j.1).F '' cdx25B_annulus
  have hAllBase_cl : IsClosed AllBase := hBase_lf.isClosed_iUnion (swInstCross_isClosed_basePunc C u δ)
  have hAllThinD_cl : IsClosed AllThinD :=
    (hGood.h04A.hR_lf.subset (swFinalRoom01_thinDonor_sub_full R)).isClosed_iUnion (swInstCross_isClosed_thinDonor R)
  have hForIn_cl (i : J_don) : IsClosed (ForIn i) :=
    (hB₀.hIn_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j => (cdx25B_regular_annulus_compact (A_in₀ j.1)).isClosed
  have hForOut_cl (i : J_don) : IsClosed (ForOut i) :=
    (hC₀.hOut_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j => (cdx25B_regular_annulus_compact (A_out₀ j.1)).isClosed
  let U_req (i : J_don) : Set M := swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i ∩ AllBaseᶜ ∩ AllThinDᶜ ∩ (ForIn i)ᶜ ∩ (ForOut i)ᶜ
  have hUreq_open (i : J_don) : IsOpen (U_req i) :=
    (((((swFinalRoom01_U_slot_req_props hFull hGood.h04A i).1).inter hAllBase_cl.isOpen_compl).inter
      hAllThinD_cl.isOpen_compl).inter (hForIn_cl i).isOpen_compl).inter (hForOut_cl i).isOpen_compl
  have hK_sub (i : J_don) : K_cyl i ⊆ U_req i := fun y hy =>
    ⟨⟨⟨⟨hShell_in_Uslot i hy,
      fun hB => by rcases Set.mem_iUnion.mp hB with ⟨x, hx⟩; exact Set.disjoint_left.mp (hBase_clear_Zout x) hx (hK_sub_Z i (hKslot_sub_Kenv i (hShell_sub_Kslot i hy)))⟩,
      fun hD => by rcases Set.mem_iUnion.mp hD with ⟨j, hj⟩; exact Set.disjoint_left.mp (hShell_disj_thinD i j) hy hj⟩,
      fun hI => by rcases Set.mem_iUnion.mp hI with ⟨⟨j, hji⟩, hj⟩; exact Set.disjoint_left.mp (hIn₀_disj_otherKslot j i hji.symm) hj (hShell_sub_Kslot i hy)⟩,
      fun hO => by rcases Set.mem_iUnion.mp hO with ⟨⟨j, hji⟩, hj⟩; exact Set.disjoint_left.mp (hKslot_pw hji.symm) (hShell_sub_Kslot i hy) (hOut₀_sub_Kslot j hj)⟩
  obtain ⟨U_safe, hUs_open, hK_Us, hUs_sub, hUs_pw, hUs_lf⟩ :=
    swFinal_exists_pairwiseDisjoint_lf_openRooms K_cyl U_req hK_cl hK_pw hK_lf hUreq_open hK_sub
  have hIn_ex : ∀ i : J_don, let l := swInstC_base (Sel := Sel) i
      ∃ A : Cdx25B2RegularAnnulus M,
        (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = (A_in₀ i).F (handleToEuc4 q.1)) ∧
        (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          ((Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv) (euc2ProdToEuc4
            ((swFinal03_z_p R i).1 + ρ_w i • tgReflY2D (flipW_eff i) (tgReflX2D (b_pole i) q.1.2.1),
              (R_hi i * (S1.ρ l).1) • tgReflX2D (b_u i) q.1.1.1))) ∧
        A.F '' cdx25B_annulus ⊆ (A_in₀ i).F '' cdx25B_annulus ∪ U_safe i ∧
        A.F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ⊆
          (A_in₀ i).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ∪ U_safe i ∧
        (∀ y ∈ A.F '' cdx25B_openAnnulus, y ∈ (A_in₀ i).F '' cdx25B_annulus ∨
          ∃ z ∈ swFinalInstCross_cyl (swFinal03_z_p R i).1 (r_u_c i) (R_max_c i),
            ‖(euc4ToEuc2Prod z).2‖ < R_hi i * (S1.ρ l).1 ∧ y = ((Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv) z) := fun i => by
    let l := swInstC_base (Sel := Sel) i; have hρl0 : 0 < (S1.ρ l).1 := (S1.ρ l).2.1
    have hmax_eq : max (ρ_0 i) (ρ_w i) = ρ_0 i := max_eq_left (hρw_le i)
    obtain ⟨hcyl_inj, hcyl_bij⟩ := swFinalInstC_wstr_bij_and_inj_of_ball l (Φ_l l) (hInjW l)
      (fun z hz => (hCyl_ballW i z hz).1) (fun z hz => (hCyl_ballW i z hz).2)
    have hceil : ∀ z ∈ swFinalInstCross_cyl (swFinal03_z_p R i).1 (r_u_c i) (R_max_c i),
        R_0 i * (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ →
          ((Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv) z ∉ (A_in₀ i).F '' cdx25B_annulus := fun z hz hgt => by
      let v' : Euc 2 := ((S1.ρ l).1)⁻¹ • (euc4ToEuc2Prod z).2
      have hv'_n : ‖v'‖ = ‖(euc4ToEuc2Prod z).2‖ / (S1.ρ l).1 := by
        dsimp only [v']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρl0.le), div_eq_inv_mul]
      have hz_eq : z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (S1.ρ l).1 • v') := by
        dsimp only [v']; rw [smul_smul, mul_inv_cancel₀ hρl0.ne', one_smul]; exact (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
      rw [hz_eq]
      exact hIn₀_cylCeiling i (euc4ToEuc2Prod z).1
        (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hz.1.le.trans (hr_uc_le i))
        v' (by rw [hv'_n]; exact (lt_div_iff₀ hρl0).mpr hgt)
        (by rw [hv'_n]; exact (div_le_iff₀ hρl0).mpr (hz.2.le.trans (hRmc_le i)))
    exact swFinalInstC_wstr_poleCollar_taperAndLift_cyl S1 l (Φ_l l) (swFinal03_z_p R i) (flipW_eff i) (b_pole i) (b_u i)
      (hρ0_pos i) (hρw_pos i) (hR0_gt1 i) (hR_lt i)
      (by rw [hmax_eq]; exact hr_uc_gt i) (hRmc_gt i)
      hcyl_bij hcyl_inj (hUs_open i) (by rw [hmax_eq]; exact hK_Us i) (A_in₀ i) (hIn₀_poleRim i) hceil
  choose A_in hIn_in hIn_out hIn_sub hIn_strict hIn_open using hIn_ex
  let b_q : J_don → Bool := fun i => b_q₀ i == b_u i
  have hOut₀_rim_all (i : J_don) (q : attachingRegion) :
      (A_out₀ i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q₀ i) q.1.1.1, tgReflX2D (b_w₀ i) q.1.2.1)) := by
    obtain ⟨⟨x, j⟩, hEq⟩ := (swFinalGroupF_slot_bijective Sel).2 i; rcases hEq with rfl; exact hOut₀_rim x j q
  have hOut_ex (i : J_don) := swFinalSeamBC_precompOut_flankMatch (A_out₀ i)
    ((Qv.Q.S.whitney (swInstC_base (Sel := Sel) i)).extMap ∘ (Φ_l (swInstC_base (Sel := Sel) i)).toEquiv)
    ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
    (swFinal03_z_p R i).1 (flipW_eff i) (b_pole i) (b_u i) (b_q₀ i) (b_w₀ i)
    (ρ_w i) (R_hi i * (S1.ρ (swInstC_base (Sel := Sel) i)).1) (hOut₀_in i) (hOut₀_rim_all i)
  choose A_out hOut_in hOut_out hOut_img hOut_openImg using hOut_ex
  have hUs_slot (i : J_don) : U_safe i ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i := fun _ hy => (hUs_sub i hy).1.1.1.1
  have hUs_base (i : J_don) (x : SwFinalGroupFPosIdx Sel) : Disjoint (U_safe i) (swFinalBasePunc C u δ x) :=
    Set.disjoint_left.mpr fun _ hy hx => (hUs_sub i hy).1.1.1.2 (Set.mem_iUnion.mpr ⟨x, hx⟩)
  have hUs_thinD (i j : J_don) : Disjoint (U_safe i) (swFinalThinDonor R j) :=
    Set.disjoint_left.mpr fun _ hy hj => (hUs_sub i hy).1.1.2 (Set.mem_iUnion.mpr ⟨j, hj⟩)
  have hUs_in0 (i j : J_don) (hji : j ≠ i) : Disjoint (U_safe i) ((A_in₀ j).F '' cdx25B_annulus) :=
    Set.disjoint_left.mpr fun _ hy hj => (hUs_sub i hy).1.2 (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)
  have hUs_out0 (i j : J_don) (hji : j ≠ i) : Disjoint (U_safe i) ((A_out₀ j).F '' cdx25B_annulus) :=
    Set.disjoint_left.mpr fun _ hy hj => (hUs_sub i hy).2 (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)
  refine ⟨b_q, b_w₀, A_in, A_out, ?_⟩
  refine {
    hInstB := {
      hRim_in := fun x j q => (hIn_in (swFinalGroupF_slot Sel x j) q).trans (hB₀.hRim_in x j q)
      hIn_pw := fun i j hij =>
        (((hB₀.hIn_pw hij).union_left (hUs_in0 i j hij.symm)).union_right
          ((hUs_in0 j i hij).symm.union_left (hUs_pw hij))).mono (hIn_sub i) (hIn_sub j)
      hIn_lf := (swInstCross_locallyFinite_union hB₀.hIn_lf hUs_lf).subset hIn_sub
      hIn_disj_allD := fun i j => ((hB₀.hIn_disj_allD i j).union_left (hUs_thinD i j)).mono_left (hIn_sub i)
      hIn_disj_ownBase := fun x j =>
        ((hB₀.hIn_disj_ownBase x j).union_left (hUs_base (swFinalGroupF_slot Sel x j) x)).mono_left
          (hIn_strict (swFinalGroupF_slot Sel x j))
      hIn_disj_otherBase := fun x y j hxy =>
        ((hB₀.hIn_disj_otherBase x y j hxy).union_left (hUs_base (swFinalGroupF_slot Sel x j) y)).mono_left
          (hIn_sub (swFinalGroupF_slot Sel x j))
      hIn_obs := fun x j => by
        have hUs_obs := (swFinalRoom01_U_slot_req_props hFull hGood.h04A (swFinalGroupF_slot Sel x j)).2.2.1
        rw [swFinalGroupF_owner_slot] at hUs_obs
        exact ((hB₀.hIn_obs x j).union_left (hUs_obs.mono_left (hUs_slot _))).mono_left (hIn_sub _)
      hIn_zero := fun i y =>
        ((hB₀.hIn_zero i y).union_left
          (((swFinalRoom01_U_slot_req_props hFull hGood.h04A i).2.2.2.1.mono_left (hUs_slot i)).mono_right
            (Set.subset_iUnion (fun z : {z : I_par // Sel.P z = ∅} => Set.range (G.C z.1).disc.core) y))).mono_left (hIn_sub i)
      hIn_N := fun x j => by
        have hUs_N := (swFinalRoom01_U_slot_req_props hFull hGood.h04A (swFinalGroupF_slot Sel x j)).2.1
        rw [swFinalGroupF_owner_slot] at hUs_N
        exact (hIn_sub _).trans (union_subset (hB₀.hIn_N x j) ((hUs_slot _).trans hUs_N))
      hTop_core_in := fun i j =>
        ((hB₀.hTop_core_in i j).union_right
          ((swFinal_topOpenCore_disj_of_topAll
            (swFinalRoom01_U_slot_req_props hFull hGood.h04A j).2.2.2.2 i).mono_right (hUs_slot j))).mono_right (hIn_sub j) }
    hInstC := {
      hRim_out := fun x j q => hOut_out (swFinalGroupF_slot Sel x j) q
      hOut_pw := fun i j hij => by dsimp only [Function.onFun]; rw [hOut_img i, hOut_img j]; exact hC₀.hOut_pw hij
      hOut_lf := by simpa only [hOut_img] using hC₀.hOut_lf
      hOut_disj_ownD := fun i => by rw [hOut_openImg i]; exact hC₀.hOut_disj_ownD i
      hOut_disj_otherD := fun i j hji => by rw [hOut_img i]; exact hC₀.hOut_disj_otherD i j hji
      hOut_obs := fun x j => by rw [hOut_img]; exact hC₀.hOut_obs x j
      hOut_zero := fun i y => by rw [hOut_img i]; exact hC₀.hOut_zero i y
      hOut_N := fun x j => by rw [hOut_img]; exact hC₀.hOut_N x j
      hTop_core_out := fun i j => by rw [hOut_img j]; exact hC₀.hTop_core_out i j }
    hOut_sub_Zenv := Set.iUnion_subset fun i => by
      rw [hOut_img i]; exact (hOut₀_sub_Kslot i).trans ((hKslot_sub_Kenv i).trans (hK_sub_Z i))
    hSeam := fun i q => (hIn_out i q).trans (hOut_in i q).symm
    hIn_open_ownOut := fun i => by
      rw [hOut_img i, Set.disjoint_left]; intro y hyIn hyOut
      rcases hIn_open i y hyIn with hy0 | ⟨z, hzC, hzLt, rfl⟩
      · exact Set.disjoint_left.mp (hIn₀_disj_ownAbove i) hy0
          ⟨hOut₀_sub_Kslot i hyOut, fun hLow => Set.disjoint_left.mp (hOut₀_disj_ownLow i) hyOut hLow⟩
      · exact hOut₀_below_Rin i z hzC hzLt hyOut
    hIn_otherOut := fun i j hji => by
      rw [hOut_img j]
      exact (((hIn₀_disj_otherKslot i j hji).mono_right (hOut₀_sub_Kslot j)).union_left
        (hUs_out0 i j hji)).mono_left (hIn_sub i) }

end Step3Combiner

#print axioms Poincare4DModern.Core.swFinalInstC_step3Pack_of_rawIn_and_4zoneOut

end Poincare4DModern.Core
