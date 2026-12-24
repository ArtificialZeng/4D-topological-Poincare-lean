/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_98B_V3BInteriorWallContract4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99A_ChainDAGToHP1Av34D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_OutEnv_StaticPoleBoxEnvelope4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA4_UnifiedABPerCrossingPack4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupC_OutgoingTubeFields4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_01D1_CliffordNeckFlat04D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_SeamAB_ExactBaseToInSeamAndOwnBaseClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Fixed `V3B` 4-Step Static-Envelope DAG Contract (`SwFinal_99B`, `CLAUDE-CMD-45` Final)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_ChainDAGToHP1Av34D`)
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

local notation "e2p" => euc4ToEuc2Prod
local notation "p2e" => euc2ProdToEuc4
local notation "snd4" => euc4SndCLM
local notation "Ann" => cdx25B_annulus
local notation "OAnn" => cdx25B_openAnnulus
local notation "MPT" => modelPuncturedTorus4D
local notation "Usub" => swFinalGroupA4Usub
local notation "pB" => cdxAstra25_partnerBase
local notation "gTor" => swFinalGroupA4Tor
local notation "rCyl" => swFinalOutEnv_retCyl
local notation "Nbr" => swFinalRoom01_N_br
local notation "USlot" => swFinalRoom01_U_slot_req
local notation "TopAll" => swFinalTopAll
local notation "ThinU" => swFinalE1ThinDonorUnion
local notation "ZeroC" => swFinalZeroCores
local notation "sBump" => swP1MidJ_02D1_shearBump
local notation "Nec" => SwarmV5.swarmRound2ModelExactNeckAndSlab
local notation "own" => swFinalGroupF_owner
local notation "BP" => swFinalBasePunc
local notation "TD" => swFinalThinDonor
local notation "gF" => swFinalGroupF_g
local notation "slF" => swFinalGroupF_slot
local notation "DonF" => CdxAstraV3BDonorFamily
local notation "RegA" => Cdx25B2RegularAnnulus
local notation "S1H" => SwarmV5.SwarmTorusStage1NeckHandoff
local notation "GenC" => Extra05EGenericCapFamily
local notation "St3O" => P1APreparedStage3Output_v5
local notation "DETI" => TwoScaleGenuineSmoothCInfDETInput
local notation "ParT" => SwarmV5.SwarmLiftedParallelTorus
local notation "zP" => swFinal03_z_p
local notation "PosI" => SwFinalGroupFPosIdx
local notation "ParB" => extra05E_sub25_parBdry
local notation "Att" => attachingRegion

section Contracts

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : DETI r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : St3O (stage4TwoRoundEta_v4 η_fill) P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

abbrev swFinal99BWstr (Φ_l : Qv.Q.S.κ → SmoothEucDiffeo 4) (l : Qv.Q.S.κ) : Euc4 → M :=
  (Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv

structure SwFinal99BQvGraphClamp
    (r_res ρ_user cut_extra α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ)
    (b_q b_w_base : Qv.Q.S.κ → Bool) (x₀ : Qv.Q.S.κ → ClosedD2) (δ₀ ρ_graph : Qv.Q.S.κ → ℝ)
    (a_k : Qv.Q.S.κ → Euc 2 → Euc 2) (φ_cut : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2) : Prop where
  hP : SwFinal03MidJ02DQvParams (Qv := Qv) r_res ρ_user cut_extra α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv
  hS2B : ∀ l, (Qv.Q.S.whitney l).core (x₀ l) = Qv.Q.q l ∧ 0 < δ₀ l ∧ 0 < ρ_graph l ∧ ρ_graph l ≤ 1 / 2 ∧
    ‖(x₀ l).1‖ + 4 * δ₀ l < Qv.Q.bandStart l ∧
    (∀ j : Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l).g,
      (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l).radiusMax j + 4 * δ₀ l <
        ‖(x₀ l).1 - (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l).u j‖) ∧
    ContDiff ℝ ∞ (a_k l) ∧ a_k l 0 = (x₀ l).1 ∧ (∀ v : Euc 2, ‖a_k l v - (x₀ l).1‖ ≤ δ₀ l / 4) ∧
    (∀ u v : Euc 2, ‖u‖ ≤ 1 → ‖v‖ ≤ ρ_graph l →
      ((Qv.Q.S.whitney l).extMap (p2e (u, v)) ∈ Nec Qv l ↔ u = a_k l v))
  hClamp : ∀ l, δ_far l ≤ δ₀ l ∧ δ_W l ≤ 2 * δ₀ l ∧ (3 / 2 : ℝ) * ρ_user l < ρ_graph l ∧
    (∀ v : Euc 2, ‖v‖ ≤ (3 / 2 : ℝ) * ρ_user l → ‖a_k l v - (x₀ l).1‖ ≤ δ_far l / 8) ∧
    InjOn (Qv.Q.S.whitney l).extMap (ball (p2e ((x₀ l).1, 0)) (δ_W l)) ∧
    (∀ α ∈ ball (0 : ℝ) (α_cut l), ∀ v ∈ closedBall (0 : Euc 2) 1, ‖φ_cut l α v‖ ≤ L_φ l * ‖v‖) ∧
    (∀ α₁ ∈ ball (0 : ℝ) (α_cut l), ∀ α₂ ∈ ball (0 : ℝ) (α_cut l),
      ∀ v ∈ closedBall (0 : Euc 2) 1, ‖φ_cut l α₁ v - φ_cut l α₂ v‖ ≤ L_αv l * |α₁ - α₂| * ‖v‖)
  hcz_sep : ∀ l (α₁ α₂ : ℝ), 0 < α₁ → α₁ < α_cut l → 0 < α₂ → α₂ < α_cut l →
    ∀ (h1 : |α₁| ≤ 1 / 16) (h2 : |α₂| ≤ 1 / 16) {w₁ w₂ : ℝ} (hw10 : 0 < w₁) (hw1 : w₁ ≤ 1 / 32)
      (hw20 : 0 < w₂) (hw2 : w₂ ≤ 1 / 32)
      (T₁ : ParT Qv l false α₁ w₁ h1 hw10 hw1) (T₂ : ParT Qv l false α₂ w₂ h2 hw20 hw2) (z₁ z₂ : ClosedD2),
      (Qv.Q.S.whitney l).core z₁ = T₁.torusMap (torusChordMap 0) →
      (Qv.Q.S.whitney l).core z₂ = T₂.torusMap (torusChordMap 0) → c_z l * |α₁ - α₂| ≤ ‖z₁.1 - z₂.1‖
  hz_near : ∀ l {α w : ℝ}, 0 < α → α ≤ cut_extra l →
    ∀ (hα : |α| ≤ 1 / 16) (hw0 : 0 < w) (hw : w ≤ 1 / 32) (T : ParT Qv l false α w hα hw0 hw) (z : ClosedD2),
      (Qv.Q.S.whitney l).core z = T.torusMap (torusChordMap 0) → ‖z.1 - (x₀ l).1‖ < δ_far l / 4
  hRetBase_clear : ∀ l (S1 : S1H Qv hLift), (S1.ρ l).1 ≤ ρ_user l →
    ∀ z ∈ ball (p2e ((x₀ l).1, 0)) (δ_W l), (S1.ρ l).1 < ‖(e2p z).2‖ →
      (Qv.Q.S.whitney l).extMap z ∉ S1.B.swarmRetainedBase S1.ρ l
  hRetCyl_clear : ∀ l (R : ℝ), R ≤ (3 / 2 : ℝ) * ρ_user l →
    ∀ z ∈ ball (p2e ((x₀ l).1, 0)) (δ_W l), R < ‖(e2p z).2‖ →
      (Qv.Q.S.whitney l).extMap z ∉ rCyl Qv l (x₀ l) (2 * δ₀ l) R
  hBuild_02D : ∀ (l : Qv.Q.S.κ) {α w_don : ℝ}, 0 < α → α < α_cut l →
    ∀ (hw0 : 0 < w_don), w_don ≤ α / 8 → ∀ (hα16 : |α| ≤ 1 / 16) (hw32 : w_don ≤ 1 / 32)
    (T_don : ParT Qv l false α w_don hα16 hw0 hw32) (z_α : ClosedD2),
    (Qv.Q.S.whitney l).core z_α = T_don.torusMap (torusChordMap 0) →
    ∀ (flipW b_pole : Bool) {R_in R_sync R_mid r_exp d_thin : ℝ},
    0 < R_in → R_in < R_sync → R_sync < R_mid → R_mid < R_col l → R_mid ≤ ρ_graph l →
    (1 + L_φ l) * R_mid < δ_far l / 4 → L_αv l * R_mid < c_z l / 4 →
    (∀ v : Euc 2, ‖v‖ ≤ R_mid → ‖a_k l v - (x₀ l).1‖ ≤ δ_far l / 8) →
    r_unell l < r_exp → r_exp < 1 / 4 → 0 < d_thin → d_thin ≤ 1 →
    let Φ_s := swFinalInstC01_Φ_str (x₀ l) (a_k l) (hS2B l).2.2.2.2.2.2.1
    let W_s := (Qv.Q.S.whitney l).extMap ∘ Φ_s.toEquiv
    let F_don := T_don.torusMap ∘ torusNormalScale (1 / 2)
    let H_don := F_don ∘ torusChordMap
    ∃ ρ_max : ℝ, 0 < ρ_max ∧ ∀ {ρ_w : ℝ}, 0 < ρ_w → ρ_w ≤ ρ_max →
      ∃ A_out : RegA M,
        (∀ q : attachingRegion, A_out.F (handleToEuc4 q.1) =
          W_s (p2e (z_α.1 + ρ_w • tgReflY2D flipW (tgReflX2D b_pole q.1.2.1), R_in • q.1.1.1))) ∧
        (∀ q : attachingRegion, A_out.F (p2e ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          H_don (p2e ((1 / 4 : ℝ) • tgReflX2D (b_q l) q.1.1.1,
            tgReflX2D (b_w_base l == (flipW == b_pole)) q.1.2.1))) ∧
        (∀ y ∈ A_out.F '' Ann,
          (∃ u' v : Euc 2, Φ_s.toEquiv (p2e (z_α.1 + u', v)) ∈ ball (p2e ((x₀ l).1, 0)) (δ_far l) ∧
            R_in ≤ ‖v‖ ∧ ‖v‖ ≤ R_mid ∧ ‖u' - sBump R_sync R_mid ‖v‖ • φ_cut l α v‖ ≤ 2 * ρ_w ∧
            y = W_s (p2e (z_α.1 + u', v)) ∧ y ∉ Nec Qv l) ∨
          ((∃ u' v : Euc 2, Φ_s.toEquiv (p2e (u', v)) ∈ ball (p2e ((x₀ l).1, 0)) (δ_W l) ∧
            R_mid < ‖v‖ ∧ y = W_s (p2e (u', v))) ∧
            y ∈ H_don '' {w : Euc4 | ‖(e2p w).1‖ < 1 / 4 ∧ ‖(e2p w).2‖ < d_thin}) ∨
          y ∈ H_don '' {w : Euc4 | r_unell l / 2 ≤ ‖(e2p w).1‖ ∧ ‖(e2p w).1‖ ≤ r_exp ∧ ‖(e2p w).2‖ < d_thin} ∨
          y ∈ H_don '' {w : Euc4 | r_exp ≤ ‖(e2p w).1‖ ∧ ‖(e2p w).1‖ ≤ 1 / 4 ∧ ‖(e2p w).2‖ ≤ 1}) ∧
        (∀ z ∈ ball (p2e ((x₀ l).1, 0)) (δ_far l), ‖(e2p z).2‖ < R_in → (Qv.Q.S.whitney l).extMap z ∉ A_out.F '' Ann) ∧
        Disjoint (A_out.F '' OAnn) (F_don '' MPT)

section SlotContracts

variable {oc : Sub24OutwardCaps Qv hLift} {S1 : S1H Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : GenC (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq)) (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

abbrev SwFinal99BThinCap (R : Bool → DonF Sel) (side : Bool) : Type :=
  ∀ i : Bool × S2BPuncIdx Sel,
    SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) side)

abbrev swFinal99BDonThin (R : Bool → DonF Sel) (d_thin : Bool × S2BPuncIdx Sel → ℝ) (i : Bool × S2BPuncIdx Sel) : Set M :=
  ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap) ''
    {w : Euc4 | ‖(e2p w).1‖ ≤ 1 / 4 ∧ ‖(e2p w).2‖ ≤ d_thin i}

abbrev swFinal99BDonRim (R : Bool → DonF Sel) (r_exp : Bool × S2BPuncIdx Sel → ℝ) (i : Bool × S2BPuncIdx Sel) : Set M :=
  ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap) ''
    {w : Euc4 | r_exp i ≤ ‖(e2p w).1‖ ∧ ‖(e2p w).1‖ ≤ 1 / 4 ∧ ‖(e2p w).2‖ ≤ 1}

abbrev swFinal99BLowSlot (R : Bool → DonF Sel) (ε_post : Qv.Q.S.κ → ℝ)
    (φ_cut : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2) (Φ_l : Qv.Q.S.κ → SmoothEucDiffeo 4)
    (ρ_cap : Bool × S2BPuncIdx Sel → ℝ) (i : Bool × S2BPuncIdx Sel) : Set M :=
  let l := pB Sel i.2
  swFinal99BWstr (Qv := Qv) Φ_l l '' {z : Euc4 | ‖(e2p z).2‖ ≤ (1 + ε_post l) * (S1.ρ l).1 ∧
    ‖(e2p z).1 - ((zP R i).1 + sBump ((1 + ε_post l / 2) * (S1.ρ l).1) ((1 + ε_post l) * (S1.ρ l).1) ‖(e2p z).2‖ •
      φ_cut l ((R i.1).num.offset i.2) (e2p z).2)‖ ≤ 2 * ρ_cap i}

structure SwFinal99BStep0Env
    (R : Bool → DonF Sel) (CA_ext : SwFinal99BThinCap R false) (CB_ext : SwFinal99BThinCap R true)
    (r_res r_unell δ_far b_clif : Qv.Q.S.κ → ℝ)
    (x₀ : Qv.Q.S.κ → ClosedD2) (δ₀ ρ_graph : Qv.Q.S.κ → ℝ)
    (a_k : Qv.Q.S.κ → Euc 2 → Euc 2) (φ_cut : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2)
    (r_u ε_post : Qv.Q.S.κ → ℝ) (Φ_l : Qv.Q.S.κ → SmoothEucDiffeo 4)
    (d_thin r_exp ρ_cap : Bool × S2BPuncIdx Sel → ℝ)
    (K_out_slot K_out_env : Bool × S2BPuncIdx Sel → Set M) (Z_out_env : Set M) : Prop where
  hClosed : IsClosed Z_out_env
  hAllCores : Disjoint Z_out_env (⋃ y, range (G.C y).disc.core)
  hParBdry : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, Disjoint Z_out_env (range (ParB y).map)
  hStage1Tori : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), Disjoint Z_out_env ((S1.t k).torusMap j '' MPT)
  hK_sub_Z : ∀ i, K_out_env i ⊆ Z_out_env
  hKslot_cpt : ∀ i, IsCompact (K_out_slot i)
  hKslot_sub_Kenv : ∀ i, K_out_slot i ⊆ K_out_env i
  hKslot_pw : Pairwise (Disjoint on K_out_slot)
  hKslot_eq : ∀ i : Bool × S2BPuncIdx Sel, let l := pB Sel i.2
    K_out_slot i = swFinal99BLowSlot R ε_post φ_cut Φ_l ρ_cap i ∪
      closure (swFinal99BDonThin R d_thin i \ rCyl Qv l (x₀ l) (r_u l) ((1 + ε_post l) * (S1.ρ l).1)) ∪
      swFinal99BDonRim R r_exp i ∪ TD R i
  hDonThin_disj_retBase : ∀ i : Bool × S2BPuncIdx Sel, let l := pB Sel i.2
    Disjoint (closure (swFinal99BDonThin R d_thin i \ rCyl Qv l (x₀ l) (r_u l) ((1 + ε_post l) * (S1.ρ l).1)))
      (S1.B.swarmRetainedBase S1.ρ l)
  hKenv_eq : ∀ i : Bool × S2BPuncIdx Sel, let l := pB Sel i.2
    K_out_env i = rCyl Qv l (x₀ l) (r_u l) ((1 + ε_post l) * (S1.ρ l).1) ∪
      swFinal99BDonThin R d_thin i ∪ swFinal99BDonRim R r_exp i ∪ TD R i
  hKenv_cpt : ∀ i, IsCompact (K_out_env i)
  hKenv_lf : LocallyFinite K_out_env
  hKenv_N : ∀ i, K_out_env i ⊆ Nbr Sel R (own Sel i)
  hRet_top : ∀ i : Bool × S2BPuncIdx Sel, let l := pB Sel i.2
    Disjoint (rCyl Qv l (x₀ l) (r_u l) ((1 + ε_post l) * (S1.ρ l).1)) (TopAll CA_ext CB_ext)
  hCornerParams : ∀ l : Qv.Q.S.κ,
    (Qv.Q.S.whitney l).core (x₀ l) = Qv.Q.q l ∧ 0 < δ₀ l ∧ 0 < ρ_graph l ∧ ρ_graph l ≤ 1 / 2 ∧
    r_u l = 2 * δ₀ l ∧ 0 < ε_post l ∧ ε_post l < 1 / 2 ∧
    (1 + ε_post l) * (S1.ρ l).1 ≤ ρ_graph l ∧ δ_far l ≤ r_u l ∧ ContDiff ℝ ∞ (a_k l) ∧ a_k l 0 = (x₀ l).1 ∧
    (∀ v : Euc 2, ‖v‖ ≤ (1 + ε_post l) * (S1.ρ l).1 → ‖a_k l v - (x₀ l).1‖ ≤ min (δ₀ l / 4) (δ_far l / 8)) ∧
    (∀ u v : Euc 2, ‖u‖ ≤ 1 → ‖v‖ ≤ ρ_graph l →
      ((Qv.Q.S.whitney l).extMap (p2e (u, v)) ∈ Nec Qv l ↔ u = a_k l v)) ∧
    (∀ z : Euc4, snd4 ((Φ_l l).toEquiv z) = snd4 z) ∧
    (∀ u v : Euc 2, ‖u - (x₀ l).1‖ ≤ δ₀ l → ‖v‖ ≤ (1 + ε_post l) * (S1.ρ l).1 →
      (Φ_l l).toEquiv (p2e (u, v)) = p2e (u + (a_k l v - (x₀ l).1), v))
  hSlotParams : ∀ i : Bool × S2BPuncIdx Sel, let l := pB Sel i.2
    0 < d_thin i ∧ d_thin i ≤ 1 / 2 ∧ d_thin i / 2 < b_clif l ∧ r_unell l < r_exp i ∧ r_exp i < 1 / 4 ∧
    0 < ρ_cap i ∧ ρ_cap i ≤ δ_far l / 16 ∧ ‖(zP R i).1 - (x₀ l).1‖ + 2 * ρ_cap i < r_u l ∧
    2 * ρ_cap i < ‖(zP R i).1 - (x₀ l).1‖
  hCyl_clear : ∀ l : Qv.Q.S.κ, ∀ u ∈ closedBall (x₀ l).1 (r_u l),
    ∀ v : Euc 2, (S1.ρ l).1 < ‖v‖ → ‖v‖ ≤ (1 + ε_post l) * (S1.ρ l).1 →
      let y := (Qv.Q.S.whitney l).extMap (p2e (u, v))
      y ∈ interior (S1.B.N l) ∧ (∀ i : Bool × S2BPuncIdx Sel, pB Sel i.2 = l → y ∈ Nbr Sel R (own Sel i)) ∧
      y ∉ TopAll CA_ext CB_ext ∧ y ∉ (⋃ x, range (G.C x).disc.core) ∧
      (∀ j : Bool × S2BPuncIdx Sel, y ∉ TD R j) ∧
      (∀ j : Bool × S2BPuncIdx Sel, pB Sel j.2 ≠ l → y ∉ swFinalE1FullDonor R j) ∧
      (∀ j : Bool × S2BPuncIdx Sel, pB Sel j.2 = l → y ∉ swGroupCReserveCollar ((R j.1).torus j.2) (r_res l)) ∧
      (y ∉ Nec Qv l → ∀ x, y ∉ swFinalSlotObs sep x)

structure SwFinal99BStep1InstAPack
    (R : Bool → DonF Sel) (CA_ext : SwFinal99BThinCap R false) (CB_ext : SwFinal99BThinCap R true)
    (Z_out_env : Set M) (C : ∀ x : PosI Sel, SmoothCap4D (ParB x.1))
    (R_src : PosI Sel → ℝ) (u : ∀ x, Fin (gF Sel x) → Euc 2) (δ ε_p : ∀ x, Fin (gF Sel x) → ℝ)
    (t_p lam c_tot scale dv_fac : S2BPuncIdx Sel → ℝ) (σ_n : S2BPuncIdx Sel → Bool)
    (Φ_sub : S2BPuncIdx Sel → Euc4 → M) (A_bend : Bool × S2BPuncIdx Sel → RegA M) : Prop where
  hInstA : SwFinal98BInstAPack sep Sel R CA_ext CB_ext C R_src u δ ε_p
  hBase_clear_Zout : ∀ x, Disjoint (BP C u δ x) Z_out_env
  hDock_A4 :
    (∀ p, 0 < lam p ∧ lam p ≤ 1 / 4 ∧ 0 < c_tot p ∧ c_tot p ≤ 1 / 16 ∧
      0 < scale p ∧ scale p ≤ 1 / 8192 ∧ 0 < dv_fac p ∧ dv_fac p ≤ 1) ∧
    (∀ p, if ((Sel.partner p.1 p.2).1).2.1.isLeft then -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 4)
      else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4)) ∧
    (∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) Usub) ∧
    (∀ p, ∀ z ∈ Usub, Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub p z) ∘ Φ_sub p) z)) ∧
    (∀ p, InjOn (Φ_sub p) Usub) ∧ Pairwise (Disjoint on fun p => Φ_sub p '' Usub) ∧ LocallyFinite (fun p => Φ_sub p '' Usub) ∧
    (∀ p, Φ_sub p '' Usub ⊆ Nbr Sel R (own Sel (true, p))) ∧
    (∀ p, Disjoint (Φ_sub p '' Usub) (TopAll CA_ext CB_ext ∪ ThinU R ∪ stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_out_env)) ∧
    (∀ p, ∀ w ∈ Usub, 3 / 8 < |w 1| → |w 1| < 5 / 8 → 1 < ‖snd4 w‖ → ‖snd4 w‖ < 17 / 16 → Φ_sub p w ∉ ZeroC G Sel) ∧
    (∀ i : Bool × S2BPuncIdx Sel, ∀ w ∈ Usub, 3 / 8 ≤ |w 1| → |w 1| ≤ 5 / 8 → 1 < ‖snd4 w‖ →
      Φ_sub i.2 w ∈ USlot sep G Sel R CA_ext CB_ext i) ∧
    (∀ p, ∀ z ∈ Usub, Φ_sub p z ∈ (S1.t (gTor Sel p).1).torusMap (gTor Sel p).2 '' MPT ↔ ‖snd4 z‖ ≤ 1) ∧
    (∀ p, ∀ z ∈ Usub, ((3 / 8 ≤ |z 1| ∧ |z 1| ≤ 5 / 8) ∨ (1 < ‖snd4 z‖ ∧ |z 3| ≤ 1 / 2)) → Φ_sub p z ∉ v6StepDKbB Qv) ∧
    (∀ p (s₁ s₂ r_v : ℝ) (u_d : Euc 2), 3 / 4 ≤ r_v → ‖u_d‖ = 1 →
      (swFinalGroupA4IsB Sel p = false → Φ_sub p (p2e (WithLp.toLp 2 ![s₁, s₂], r_v • u_d)) =
        (S1.t (gTor Sel p).1).torusMap (gTor Sel p).2 (torusThickMap
          (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u_d))) ∧
      (swFinalGroupA4IsB Sel p = true → Φ_sub p (p2e (WithLp.toLp 2 ![s₁, s₂], r_v • u_d)) =
        (S1.t (gTor Sel p).1).torusMap (gTor Sel p).2 (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0) (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
          ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u_d))))
  hRim_bend : ∀ x (j : Fin (gF Sel x)) (q : Att),
    (A_bend (slF Sel x j)).F (handleToEuc4 q.1) = (C x).disc.extMap (p2e (u x j + δ x j • q.1.1.1, q.1.2.1))
  hBend_outerRim : ∀ (i : Bool × S2BPuncIdx Sel) (q : Att),
    (A_bend i).F (p2e ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = Φ_sub i.2 (p2e
      (WithLp.toLp 2 ![scale i.2 * q.1.2.1 0, swFinalSeamAB_s2Bend i.1],
       (67 / 64 + (if σ_n i.2 then (1 : ℝ) else -1) * (dv_fac i.2 * (scale i.2 / 9)) * q.1.2.1 1) • tgReflX2D i.1 q.1.1.1))
  hBend_geom :
    Pairwise (Disjoint on fun i => (A_bend i).F '' Ann) ∧ LocallyFinite (fun i => (A_bend i).F '' Ann) ∧
    (∀ i, (A_bend i).F '' Ann ⊆ USlot sep G Sel R CA_ext CB_ext i) ∧
    (∀ i, Disjoint ((A_bend i).F '' Ann) (ThinU R ∪ Z_out_env)) ∧
    (∀ i, ∀ z ∈ Ann, ∃ w ∈ Usub, (A_bend i).F z = Φ_sub i.2 w ∧
      (if i.1 then 3 / 8 < w 1 ∧ w 1 < 5 / 8 else -(5 / 8) < w 1 ∧ w 1 < -(3 / 8)) ∧
      1 < ‖snd4 w‖ ∧ (1 < ‖euc4FstCLM z‖ → ‖snd4 w‖ < 17 / 16) ∧
      (z ∈ OAnn → (if i.1 then (1 : ℝ) else -1) * (w 1 - swFinalSeamAB_s2Bend i.1) < 0))
  hBase_dockStripClear : ∀ p x (w : Euc4), w ∈ Usub → 3 / 8 < |w 1| → |w 1| < 5 / 8 →
    1 < ‖snd4 w‖ → ‖snd4 w‖ < 17 / 16 → Φ_sub p w ∉ BP C u δ x

structure SwFinal99BStep2RawInPack
    (R : Bool → DonF Sel) (CA_ext : SwFinal99BThinCap R false) (CB_ext : SwFinal99BThinCap R true)
    (x₀ : Qv.Q.S.κ → ClosedD2) (δ₀ ε_post : Qv.Q.S.κ → ℝ) (Φ_l : Qv.Q.S.κ → SmoothEucDiffeo 4)
    (ρ_cap : Bool × S2BPuncIdx Sel → ℝ) (K_out_slot : Bool × S2BPuncIdx Sel → Set M)
    (C : ∀ x : PosI Sel, SmoothCap4D (ParB x.1))
    (u : ∀ x, Fin (gF Sel x) → Euc 2) (δ : ∀ x, Fin (gF Sel x) → ℝ)
    (flipW_eff b_pole b_u : Bool × S2BPuncIdx Sel → Bool)
    (ρ_0 R_0 r_u_ceil δ_ceil : Bool × S2BPuncIdx Sel → ℝ) (A_in₀ : Bool × S2BPuncIdx Sel → RegA M) : Prop where
  hInstB_raw : SwFinalInstBPack sep Sel R CA_ext CB_ext C u δ A_in₀
  hρ0_pos : ∀ i, 0 < ρ_0 i
  hρ0_le : ∀ i, ρ_0 i < r_u_ceil i ∧ ρ_0 i ≤ ρ_cap i
  hR0_gt1 : ∀ i, 1 < R_0 i
  hR0_lt_eps : ∀ i, R_0 i < 1 + ε_post (pB Sel i.2) / 4
  hru_pos : ∀ i, 0 < r_u_ceil i
  hδc_pos : ∀ i, 0 < δ_ceil i
  hIn₀_poleRim : ∀ (i : Bool × S2BPuncIdx Sel) (q : Att), let l := pB Sel i.2
    (A_in₀ i).F (p2e ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = swFinal99BWstr (Qv := Qv) Φ_l l (p2e
      ((zP R i).1 + ρ_0 i • tgReflY2D (flipW_eff i) (tgReflX2D (b_pole i) q.1.2.1),
        (R_0 i * (S1.ρ l).1) • tgReflX2D (b_u i) q.1.1.1))
  hIn₀_cylCeiling : ∀ i : Bool × S2BPuncIdx Sel, let l := pB Sel i.2
    ∀ u' ∈ closedBall (zP R i).1 (r_u_ceil i), ∀ v' : Euc 2, R_0 i < ‖v'‖ → ‖v'‖ ≤ R_0 i + δ_ceil i →
      swFinal99BWstr (Qv := Qv) Φ_l l (p2e (u', (S1.ρ l).1 • v')) ∉ (A_in₀ i).F '' Ann
  hIn₀_disj_otherKslot : ∀ i j, j ≠ i → Disjoint ((A_in₀ i).F '' Ann) (K_out_slot j)
  hIn₀_disj_ownAbove : ∀ i : Bool × S2BPuncIdx Sel, let l := pB Sel i.2
    Disjoint ((A_in₀ i).F '' Ann) (K_out_slot i \ (swFinal99BWstr (Qv := Qv) Φ_l l ''
      {z : Euc4 | ‖(e2p z).1 - (x₀ l).1‖ ≤ δ₀ l ∧ ‖(e2p z).2‖ ≤ R_0 i * (S1.ρ l).1}))

theorem swFinal99B_step1_Zbases_clear
    {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ} {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_res : Set M} {R : Bool → DonF Sel}
    {CA_ext : SwFinal99BThinCap R false} {CB_ext : SwFinal99BThinCap R true}
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {C : ∀ x : PosI Sel, SmoothCap4D (ParB x.1)} {R_src : PosI Sel → ℝ}
    {u : ∀ x, Fin (gF Sel x) → Euc 2} {δ ε_p : ∀ x, Fin (gF Sel x) → ℝ}
    (hInstA : SwFinal98BInstAPack sep Sel R CA_ext CB_ext C R_src u δ ε_p) :
    SwFinal99AZBasesClear (S1 := S1) (swFinalCrossABAllBasePunc C u δ) := by
  obtain ⟨h1, h2, h3⟩ := swFinalCrossAB_allBasePunc_closed_and_clear_wire03B h04A.hHalf C u δ
    hInstA.hC_punc_lower hInstA.hBase_lf hInstA.hBase_P1
  exact ⟨h1, h2, h3⟩

end SlotContracts
end Contracts

section FixedContractCloser

abbrev SwFinal99BForall08F2
    (F : ∀ {η_fill : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : DETI r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      {Qv : St3O (stage4TwoRoundEta_v4 η_fill) P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
      {oc : Sub24OutwardCaps Qv hLift} (S1 : S1H Qv hLift) (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
      (G : GenC (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq)) (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
      (Sel : Extra05EPunctureSelection G) (R : Bool → DonF Sel),
      SwFinal99BThinCap R false → SwFinal99BThinCap R true →
      (Qv.Q.S.κ → ℝ) → (Qv.Q.S.κ → ℝ) → (Qv.Q.S.κ → ℝ) → (Qv.Q.S.κ → ℝ) →
      (Qv.Q.S.κ → ClosedD2) → (Qv.Q.S.κ → ℝ) → (Qv.Q.S.κ → ℝ) →
      (Qv.Q.S.κ → Euc 2 → Euc 2) → (Qv.Q.S.κ → ℝ → Euc 2 → Euc 2) → Prop) : Prop :=
  ∀ (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : DETI r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : St3O (stage4TwoRoundEta_v4 η_fill) P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (_hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {r_res ρ_user cut_extra α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ}
    {b_q b_w_base : Qv.Q.S.κ → Bool} {x₀ : Qv.Q.S.κ → ClosedD2} {δ₀ ρ_graph : Qv.Q.S.κ → ℝ}
    {a_k : Qv.Q.S.κ → Euc 2 → Euc 2} {φ_cut : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2},
    SwFinal99BQvGraphClamp (hLift := hLift) r_res ρ_user cut_extra α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv b_q b_w_base x₀ δ₀ ρ_graph a_k φ_cut →
    ∀ {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {S1 : S1H Qv hLift} {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
      {G : GenC (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq)) (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
      {Sel : Extra05EPunctureSelection G} {R : Bool → DonF Sel} {CA : SwFinal99BThinCap R false} {CB : SwFinal99BThinCap R true} {b_clif : Qv.Q.S.κ → ℝ},
      SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA CB b_clif →
      F S1 sep G Sel R CA CB r_res r_unell δ_far b_clif x₀ δ₀ ρ_graph a_k φ_cut

/-- Fixed 4-step static-envelope DAG contract (`hStep0 → hStep1 → hStep2 → hStep3 → hP1A_v3`). -/
theorem swFinal99B_hP1A_v3_of_staticEnv_4step_DAG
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
    Poincare4DModern.Core.hP1A_v3 := by
  refine swFinal98B_hP1A_v3_of_instPacks ?_
  intro η M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨rr, ρu, ce, αc, rp, Rc, ru, δW, df, cz, Lφ, Lα, bq0, bwb, x₀, δ₀, ρg, ak, fc, hQv, hEnvEx⟩ := hStep0 η Qv hLift hEx
  refine ⟨rr, ρu, ce, hQv.hP.hr_pos, hQv.hP.hr_le, hQv.hP.hρ_pos, hQv.hP.hcut_pos, fun oc pr ε S1 sep Zr G Sel R CA CB bc hGood => ?_⟩
  obtain ⟨r_u, εp, Φ, dt, re, ρc, Ks, Ke, Z, hEnv⟩ := hEnvEx hGood
  obtain ⟨C, Rs, u, δ, εb, tp, lam, ct, sc, dv, σ, Φs, Ab, hP1⟩ := hStep1 η Qv hLift hEx hQv hGood hEnv
  obtain ⟨f, bp, bu, ρ0, R0, ruc, δc, Ai, hP2⟩ := hStep2 η Qv hLift hEx hQv hGood hEnv hP1 (swFinal99B_step1_Zbases_clear hGood.h04A hP1.hInstA)
  obtain ⟨bq, bw, Ai', Ao, hP3⟩ := hStep3 η Qv hLift hEx hQv hGood hEnv hP1 hP2
  exact ⟨C, Rs, u, δ, εb, bq, bw, Ai', Ao, hP1.hInstA, hP3.hInstB, hP3.hInstC,
    swFinalCrossAB_instCrossPack_of_seam_and_outClear C u δ Ai' Ao hP3.hSeam
      (fun x => (hP1.hBase_clear_Zout x).mono_right hP3.hOut_sub_Zenv) hP3.hIn_open_ownOut hP3.hIn_otherOut⟩

end FixedContractCloser

#print axioms Poincare4DModern.Core.swFinal99B_step1_Zbases_clear
#print axioms Poincare4DModern.Core.swFinal99B_hP1A_v3_of_staticEnv_4step_DAG

end Poincare4DModern.Core
