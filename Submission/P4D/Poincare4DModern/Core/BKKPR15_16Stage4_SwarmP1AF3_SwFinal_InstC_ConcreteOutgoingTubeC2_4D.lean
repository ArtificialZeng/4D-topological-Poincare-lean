/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_ConcreteOutgoingTubeC2A_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Group C (`SwFinal_InstC`, Part C2): Complete Pre-`99B` Step 3 Unconditional Bridge
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_ConcreteOutgoingTubeC2_4D`)

Strictly `≤ 30 KB`, zero `SwFinal_99B` imports: wires `SwFinal_InstC_01`'s 4-zone straightened
builder, `hRetCyl_clear`, and the raw fields of `SwFinal99BStep0Env` / `Step1InstAPack` /
`Step2RawInPack` directly into `SwFinal99AStep3OutAndCrossPack` (all 6 fields).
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

section Step3Pre99BBridge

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
local notation "p2e" => euc2ProdToEuc4
local notation "e2p" => euc4ToEuc2Prod
local notation "bOf" => swInstC_base (Sel := Sel)
local notation "zp" => swFinal03_z_p R
local notation "sBump" => swP1MidJ_02D1_shearBump

/-- **Complete Pre-`99B` Step 3 Unconditional Bridge (`swFinalInstC_step3Pack_of_99BData`)**:
Closes ALL 6 fields of `SwFinal99AStep3OutAndCrossPack` directly from the raw fields of
`SwFinal99BQvGraphClamp` (upgraded with `SwFinal_InstC_01` + `hRetCyl_clear`), `SwFinal99BStep0Env`,
`SwFinal99BStep1InstAPack`, and `SwFinal99BStep2RawInPack` (with strict `ρ_0 i < r_u_ceil i`). -/
theorem swFinalInstC_step3Pack_of_99BData
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif)
    {α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ}
    {b_q_qv b_w_base : Qv.Q.S.κ → Bool} {x₀ : Qv.Q.S.κ → ClosedD2} {δ₀ ρ_graph : Qv.Q.S.κ → ℝ}
    {a_k : Qv.Q.S.κ → Euc 2 → Euc 2} {φ_str : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2}
    {Φ_str : Qv.Q.S.κ → SmoothEucDiffeo 4}
    (hP : SwFinal03MidJ02DQvParams (Qv := Qv) r_res ρ_user cut_extra α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv)
    (hS2B_band : ∀ l, ‖(x₀ l).1‖ + 4 * δ₀ l < Qv.Q.bandStart l)
    (hS2B_punc : ∀ l (j : Fin (S1.C l).g), (S1.C l).radiusMax j + 4 * δ₀ l < ‖(x₀ l).1 - (S1.C l).u j‖)
    (hClamp_δ : ∀ l, δ_far l ≤ δ₀ l ∧ δ_W l ≤ 2 * δ₀ l)
    (hInjW : ∀ l, Set.InjOn (Qv.Q.S.whitney l).extMap (Metric.ball (p2e ((x₀ l).1, 0)) (δ_W l)))
    (hφ_bd : ∀ l, ∀ α ∈ Metric.ball (0 : ℝ) (α_cut l), ∀ v ∈ Metric.closedBall (0 : Euc 2) 1, ‖φ_str l α v‖ ≤ L_φ l * ‖v‖)
    (hφ_lip : ∀ l, ∀ α₁ ∈ Metric.ball (0 : ℝ) (α_cut l), ∀ α₂ ∈ Metric.ball (0 : ℝ) (α_cut l),
      ∀ v ∈ Metric.closedBall (0 : Euc 2) 1, ‖φ_str l α₁ v - φ_str l α₂ v‖ ≤ L_αv l * |α₁ - α₂| * ‖v‖)
    (hcz_sep : ∀ l (α₁ α₂ : ℝ), 0 < α₁ → α₁ < α_cut l → 0 < α₂ → α₂ < α_cut l →
      ∀ (h1 : |α₁| ≤ 1 / 16) (h2 : |α₂| ≤ 1 / 16) {w₁ w₂ : ℝ} (hw10 : 0 < w₁) (hw1 : w₁ ≤ 1 / 32)
        (hw20 : 0 < w₂) (hw2 : w₂ ≤ 1 / 32)
        (T₁ : SwarmV5.SwarmLiftedParallelTorus Qv l false α₁ w₁ h1 hw10 hw1)
        (T₂ : SwarmV5.SwarmLiftedParallelTorus Qv l false α₂ w₂ h2 hw20 hw2) (z₁ z₂ : ClosedD2),
        (Qv.Q.S.whitney l).core z₁ = T₁.torusMap (torusChordMap 0) →
        (Qv.Q.S.whitney l).core z₂ = T₂.torusMap (torusChordMap 0) → c_z l * |α₁ - α₂| ≤ ‖z₁.1 - z₂.1‖)
    (hz_near : ∀ l {α w : ℝ}, 0 < α → α ≤ cut_extra l →
      ∀ (hα : |α| ≤ 1 / 16) (hw0 : 0 < w) (hw : w ≤ 1 / 32)
        (T : SwarmV5.SwarmLiftedParallelTorus Qv l false α w hα hw0 hw) (z : ClosedD2),
        (Qv.Q.S.whitney l).core z = T.torusMap (torusChordMap 0) → ‖z.1 - (x₀ l).1‖ < δ_far l / 4)
    (hRetGuard : ∀ l (z : Euc4), z ∈ Metric.ball (p2e ((x₀ l).1, 0)) (δ_W l) →
      (S1.ρ l).1 < ‖(e2p z).2‖ → (Qv.Q.S.whitney l).extMap z ∉ S1.B.swarmRetainedBase S1.ρ l)
    (hRetCyl : ∀ l (R_c : ℝ), R_c ≤ (3 / 2 : ℝ) * ρ_user l →
      ∀ z ∈ Metric.ball (p2e ((x₀ l).1, 0)) (δ_W l), R_c < ‖(e2p z).2‖ →
        (Qv.Q.S.whitney l).extMap z ∉ swFinalOutEnv_retCyl Qv l (x₀ l) (2 * δ₀ l) R_c)
    (hΦstr_snd : ∀ l (z : Euc4), (e2p ((Φ_str l).toEquiv z)).2 = (e2p z).2)
    (hΦstr_loc : ∀ l (u v : Euc 2), ‖u - (x₀ l).1‖ ≤ δ₀ l → ‖v‖ ≤ (3 / 2 : ℝ) * ρ_user l →
      (Φ_str l).toEquiv (p2e (u, v)) = p2e (u + (a_k l v - (x₀ l).1), v))
    (hBuild_InstC01 : ∀ (l : Qv.Q.S.κ) {α w_don : ℝ}, 0 < α → α < α_cut l →
      ∀ (hw0 : 0 < w_don), w_don ≤ α / 8 → ∀ (hα16 : |α| ≤ 1 / 16) (hw32 : w_don ≤ 1 / 32)
      (T_don : SwarmV5.SwarmLiftedParallelTorus Qv l false α w_don hα16 hw0 hw32) (z_α : ClosedD2),
      (Qv.Q.S.whitney l).core z_α = T_don.torusMap (torusChordMap 0) →
      ∀ (flipW b_pole : Bool) {R_in R_sync R_mid r_exp d_thin : ℝ},
        0 < R_in → R_in < R_sync → R_sync < R_mid → R_mid < R_col l → R_mid ≤ ρ_graph l →
        (1 + L_φ l) * R_mid < δ_far l / 4 → L_αv l * R_mid < c_z l / 4 →
        (∀ v : Euc 2, ‖v‖ ≤ R_mid → ‖a_k l v - (x₀ l).1‖ ≤ δ_far l / 8) →
        r_unell l < r_exp → r_exp < 1 / 4 → 0 < d_thin → d_thin ≤ 1 →
        let F_don := T_don.torusMap ∘ torusNormalScale (1 / 2)
        let H_don := F_don ∘ torusChordMap
        let W_str_0 := (Qv.Q.S.whitney l).extMap ∘ (Φ_str l).toEquiv
        ∃ ρ_max : ℝ, 0 < ρ_max ∧
          ∀ {ρ_w : ℝ}, 0 < ρ_w → ρ_w ≤ ρ_max →
            ∃ A_out : Cdx25B2RegularAnnulus M,
              (∀ q : attachingRegion, A_out.F (handleToEuc4 q.1) =
                W_str_0 (p2e (z_α.1 + ρ_w • tgReflY2D flipW (tgReflX2D b_pole q.1.2.1), R_in • q.1.1.1))) ∧
              (∀ q : attachingRegion, A_out.F (p2e ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                H_don (p2e ((1 / 4 : ℝ) • tgReflX2D (b_q_qv l) q.1.1.1,
                  tgReflX2D (b_w_base l == (flipW == b_pole)) q.1.2.1))) ∧
              (∀ y ∈ A_out.F '' cdx25B_annulus,
                (∃ u' v : Euc 2,
                  (Φ_str l).toEquiv (p2e (z_α.1 + u', v)) ∈ Metric.ball (p2e ((x₀ l).1, 0)) (δ_far l) ∧
                  R_in ≤ ‖v‖ ∧ ‖v‖ ≤ R_mid ∧
                  ‖u' - swP1MidJ_02D1_shearBump R_sync R_mid ‖v‖ • φ_str l α v‖ ≤ 2 * ρ_w ∧
                  y = W_str_0 (p2e (z_α.1 + u', v)) ∧ y ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l) ∨
                ((∃ u' v : Euc 2,
                  (Φ_str l).toEquiv (p2e (u', v)) ∈ Metric.ball (p2e ((x₀ l).1, 0)) (δ_W l) ∧
                  R_mid < ‖v‖ ∧ y = W_str_0 (p2e (u', v))) ∧
                  y ∈ H_don '' {w : Euc4 | ‖(e2p w).1‖ < 1 / 4 ∧ ‖(e2p w).2‖ < d_thin}) ∨
                y ∈ H_don '' {w : Euc4 | r_unell l / 2 ≤ ‖(e2p w).1‖ ∧ ‖(e2p w).1‖ ≤ r_exp ∧ ‖(e2p w).2‖ < d_thin} ∨
                y ∈ H_don '' {w : Euc4 | r_exp ≤ ‖(e2p w).1‖ ∧ ‖(e2p w).1‖ ≤ 1 / 4 ∧ ‖(e2p w).2‖ ≤ 1}) ∧
              (∀ z ∈ Metric.ball (p2e ((x₀ l).1, 0)) (δ_far l),
                ‖(e2p z).2‖ < R_in → (Qv.Q.S.whitney l).extMap z ∉ A_out.F '' cdx25B_annulus) ∧
              Disjoint (A_out.F '' cdx25B_openAnnulus) (F_don '' modelPuncturedTorus4D))
    {ε_post : Qv.Q.S.κ → ℝ} {Φ_l : Qv.Q.S.κ → SmoothEucDiffeo 4}
    {d_thin r_exp ρ_cap : J_don → ℝ} {K_out_slot K_out_env : J_don → Set M} {Z_out_env : Set M}
    (hStage1Tori : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), Disjoint Z_out_env ((S1.t k).torusMap j '' modelPuncturedTorus4D))
    (hK_sub_Z : ∀ i, K_out_env i ⊆ Z_out_env) (hKslot_sub_Kenv : ∀ i, K_out_slot i ⊆ K_out_env i)
    (hKslot_pw : Pairwise (Disjoint on K_out_slot))
    (hKslot_contains : ∀ i : J_don, let l := bOf i
      (((Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv) ''
        {z : Euc4 | ‖(e2p z).2‖ ≤ (1 + ε_post l) * (S1.ρ l).1 ∧
          ‖(e2p z).1 - ((zp i).1 + sBump ((1 + ε_post l / 2) * (S1.ρ l).1) ((1 + ε_post l) * (S1.ρ l).1) ‖(e2p z).2‖ •
              φ_str l ((R i.1).num.offset i.2) (e2p z).2)‖ ≤ 2 * ρ_cap i}) ∪
      ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap '' {w : Euc4 | ‖(e2p w).1‖ ≤ 1 / 4 ∧ ‖(e2p w).2‖ ≤ d_thin i} \
        swFinalOutEnv_retCyl Qv l (x₀ l) (2 * δ₀ l) ((1 + ε_post l) * (S1.ρ l).1)) ∪
      swGroupCReserveCollar ((R i.1).torus i.2) (r_exp i) ∪ swFinalThinDonor R i ⊆ K_out_slot i)
    (hKenv_rim : ∀ i : J_don, swGroupCReserveCollar ((R i.1).torus i.2) (r_exp i) ⊆ K_out_env i)
    (hCorner : ∀ l : Qv.Q.S.κ,
      0 < δ₀ l ∧ 0 < ρ_graph l ∧ ρ_graph l ≤ 1 / 2 ∧ 0 < ε_post l ∧ ε_post l < 1 / 2 ∧
      (1 + ε_post l) * (S1.ρ l).1 ≤ ρ_graph l ∧
      (∀ v : Euc 2, ‖v‖ ≤ (1 + ε_post l) * (S1.ρ l).1 → ‖a_k l v - (x₀ l).1‖ ≤ min (δ₀ l / 4) (δ_far l / 8)) ∧
      (∀ u v : Euc 2, ‖u‖ ≤ 1 → ‖v‖ ≤ ρ_graph l →
        ((Qv.Q.S.whitney l).extMap (p2e (u, v)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l ↔ u = a_k l v)) ∧
      (∀ z : Euc4, (e2p ((Φ_l l).toEquiv z)).2 = (e2p z).2) ∧
      (∀ u v : Euc 2, ‖u - (x₀ l).1‖ ≤ δ₀ l → ‖v‖ ≤ (1 + ε_post l) * (S1.ρ l).1 →
        (Φ_l l).toEquiv (p2e (u, v)) = p2e (u + (a_k l v - (x₀ l).1), v)))
    (hSlot : ∀ i : J_don, let l := bOf i
      0 < d_thin i ∧ d_thin i ≤ 1 / 2 ∧ d_thin i / 2 < b_clif l ∧ r_unell l < r_exp i ∧ r_exp i < 1 / 4 ∧
      0 < ρ_cap i ∧ ρ_cap i ≤ δ_far l / 16 ∧ 2 * ρ_cap i < ‖(zp i).1 - (x₀ l).1‖)
    (hCyl_clear : ∀ l, ∀ u' ∈ Metric.closedBall (x₀ l).1 (2 * δ₀ l), ∀ v : Euc 2,
      (S1.ρ l).1 < ‖v‖ → ‖v‖ ≤ (1 + ε_post l) * (S1.ρ l).1 →
      let y := (Qv.Q.S.whitney l).extMap (p2e (u', v))
      y ∈ interior (S1.B.N l) ∧ (∀ i : J_don, bOf i = l → y ∈ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i)) ∧
      y ∉ swFinalTopAll CA_ext CB_ext ∧ y ∉ (⋃ x : I_par, Set.range (G.C x).disc.core) ∧
      (∀ j : J_don, y ∉ swFinalThinDonor R j) ∧ (∀ j : J_don, bOf j ≠ l → y ∉ swFinalE1FullDonor R j) ∧
      (∀ j : J_don, bOf j = l → y ∉ swGroupCReserveCollar ((R j.1).torus j.2) (r_res l)) ∧
      (y ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l → ∀ x : I_par, y ∉ swFinalSlotObs sep x))
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2} {δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hBase_lf : LocallyFinite (swFinalBasePunc C u δ))
    (hBase_clear_Zout : ∀ x, Disjoint (swFinalBasePunc C u δ x) Z_out_env)
    {flipW_eff b_pole b_u : J_don → Bool} {ρ_0 R_0 r_u_ceil δ_ceil : J_don → ℝ} {A_in₀ : J_don → Cdx25B2RegularAnnulus M}
    (hB₀ : SwFinalInstBPack sep Sel R CA_ext CB_ext C u δ A_in₀)
    (hρ0_pos : ∀ i, 0 < ρ_0 i) (hρ0_lt_ceil : ∀ i, ρ_0 i < r_u_ceil i) (hρ0_le_cap : ∀ i, ρ_0 i ≤ ρ_cap i)
    (hR0_gt1 : ∀ i, 1 < R_0 i) (hR0_lt_eps : ∀ i, R_0 i < 1 + ε_post (bOf i) / 4)
    (hδc_pos : ∀ i, 0 < δ_ceil i)
    (hIn₀_poleRim : ∀ (i : J_don) (q : attachingRegion), let l := bOf i
      (A_in₀ i).F (p2e ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = ((Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv)
        (p2e ((zp i).1 + ρ_0 i • tgReflY2D (flipW_eff i) (tgReflX2D (b_pole i) q.1.2.1),
          (R_0 i * (S1.ρ l).1) • tgReflX2D (b_u i) q.1.1.1)))
    (hIn₀_cylCeiling : ∀ i : J_don, let l := bOf i
      ∀ u' ∈ Metric.closedBall (zp i).1 (r_u_ceil i), ∀ v' : Euc 2, R_0 i < ‖v'‖ → ‖v'‖ ≤ R_0 i + δ_ceil i →
        ((Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv) (p2e (u', (S1.ρ l).1 • v')) ∉ (A_in₀ i).F '' cdx25B_annulus)
    (hIn₀_disj_otherKslot : ∀ i j, j ≠ i → Disjoint ((A_in₀ i).F '' cdx25B_annulus) (K_out_slot j))
    (hIn₀_disj_ownAbove : ∀ i : J_don, let l := bOf i
      Disjoint ((A_in₀ i).F '' cdx25B_annulus) (K_out_slot i \ (((Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv) ''
        {z : Euc4 | ‖(e2p z).1 - (x₀ l).1‖ ≤ δ₀ l ∧ ‖(e2p z).2‖ ≤ R_0 i * (S1.ρ l).1}))) :
    ∃ (b_q b_w : J_don → Bool) (A_in A_out : J_don → Cdx25B2RegularAnnulus M),
      SwFinal99AStep3OutAndCrossPack sep Sel R CA_ext CB_ext Z_out_env C u δ b_q b_w A_in A_out := by
  classical
  let R_sync (l : Qv.Q.S.κ) : ℝ := (1 + ε_post l / 2) * (S1.ρ l).1
  let R_mid (l : Qv.Q.S.κ) : ℝ := (1 + ε_post l) * (S1.ρ l).1
  let σ (l : Qv.Q.S.κ) (s : ℝ) : ℝ := sBump (R_sync l) (R_mid l) s
  let R_hi (i : J_don) : ℝ := R_0 i + min (δ_ceil i) (ε_post (bOf i) / 4) / 2
  let r_u_c (i : J_don) : ℝ := ρ_0 i + min (r_u_ceil i - ρ_0 i) (ρ_cap i) / 2
  let R_max_c (i : J_don) : ℝ := (R_0 i + min (δ_ceil i) (ε_post (bOf i) / 4) * (3 / 4 : ℝ)) * (S1.ρ (bOf i)).1
  have hmin_pos (i : J_don) : 0 < min (δ_ceil i) (ε_post (bOf i) / 4) := lt_min (hδc_pos i) (by linarith [(hCorner (bOf i)).2.2.2.1])
  have hRhi_gt (i : J_don) : R_0 i < R_hi i := by dsimp only [R_hi]; linarith [hmin_pos i]
  have hRhi_gt1 (i : J_don) : 1 < R_hi i := (hR0_gt1 i).trans (hRhi_gt i)
  have hRhi_lt_sync (i : J_don) : R_hi i < 1 + ε_post (bOf i) / 2 := by
    have hle : min (δ_ceil i) (ε_post (bOf i) / 4) ≤ ε_post (bOf i) / 4 := min_le_right _ _
    dsimp only [R_hi]; linarith [hR0_lt_eps i, (hCorner (bOf i)).2.2.2.1]
  have hRmc_lt_sync (i : J_don) : R_max_c i < R_sync (bOf i) := by
    have hle : min (δ_ceil i) (ε_post (bOf i) / 4) ≤ ε_post (bOf i) / 4 := min_le_right _ _
    dsimp only [R_max_c, R_sync]; nlinarith [hR0_lt_eps i, (hCorner (bOf i)).2.2.2.1, (S1.ρ (bOf i)).2.1]
  have hRmid_le_32 (l : Qv.Q.S.κ) : R_mid l ≤ (3 / 2 : ℝ) * ρ_user l := by
    dsimp only [R_mid]; nlinarith [(hCorner l).2.2.2.2.1, hGood.h04A.hρ l, (S1.ρ l).2.1]
  have hRmid_bd (l : Qv.Q.S.κ) : (S1.ρ l).1 < R_mid l ∧ R_mid l ≤ (1 + ε_post l) * (S1.ρ l).1 ∧ R_mid l ≤ 1 := by
    have hC := hCorner l; refine ⟨by dsimp only [R_mid]; nlinarith [hC.2.2.2.1, (S1.ρ l).2.1], le_rfl, ?_⟩
    exact hC.2.2.2.2.2.1.trans (hC.2.2.1.trans (by norm_num))
  have hRmid_far (l : Qv.Q.S.κ) : (1 + L_φ l) * R_mid l < δ_far l / 4 :=
    (mul_le_mul_of_nonneg_left (hRmid_le_32 l) (by linarith [hP.hLφ_pos l])).trans_lt (hP.hδfar_bd l)
  have hα_lt (i : J_don) : (R i.1).num.offset i.2 < α_cut (bOf i) := (hGood.h04A.hCut i).trans_lt (hP.hcut_lt_αcut _)
  have hα_ball (i : J_don) : (R i.1).num.offset i.2 ∈ Metric.ball (0 : ℝ) (α_cut (bOf i)) := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ((R i.1).num.offset_pos i.2)]; exact hα_lt i
  have hz_near_i (i : J_don) : ‖(zp i).1 - (x₀ (bOf i)).1‖ < δ_far (bOf i) / 4 :=
    hz_near _ ((R i.1).num.offset_pos i.2) (hGood.h04A.hCut i) ((R i.1).num.offset_bd i.2)
      ((R i.1).num.width_pos i.2) ((R i.1).num.width_bd i.2) ((R i.1).torus i.2) (zp i) (swFinal03_z_p_props R i).2.2.2.1
  have hΦ_eq_loc (l : Qv.Q.S.κ) (u' v : Euc 2) (hu : ‖u' - (x₀ l).1‖ ≤ δ₀ l) (hv : ‖v‖ ≤ R_mid l) :
      (Φ_str l).toEquiv (p2e (u', v)) = (Φ_l l).toEquiv (p2e (u', v)) := by
    rw [hΦstr_loc l u' v hu (hv.trans (hRmid_le_32 l)), (hCorner l).2.2.2.2.2.2.2.2.2 u' v hu hv]
  obtain ⟨gap_α, _, _, _, _, _, _, _, hgap_α, _⟩ := swFinal03_exists_sameBase_gaps_and_poleRooms hFull hGood
  choose ρ_max hρmax0 hBuild_i using fun i : J_don =>
    let l := bOf i; let hC := hCorner l; let hS := hSlot i; let hρ0 := (S1.ρ l).2.1
    hBuild_InstC01 l ((R i.1).num.offset_pos i.2) (hα_lt i) ((R i.1).num.width_pos i.2) ((R i.1).num.width_le i.2)
      ((R i.1).num.offset_bd i.2) ((R i.1).num.width_bd i.2) ((R i.1).torus i.2) (zp i) (swFinal03_z_p_props R i).2.2.2.1
      (flipW_eff i) (b_pole i) (by nlinarith [hRhi_gt1 i, hρ0]) (mul_lt_mul_of_pos_right (hRhi_lt_sync i) hρ0)
      (by dsimp only [R_sync, R_mid]; nlinarith [hC.2.2.2.1, hρ0]) ((hRmid_le_32 l).trans_lt (hP.hRcol_bd l)) hC.2.2.2.2.2.1
      (hRmid_far l) (by have := hP.hcz_bd l; nlinarith [hRmid_le_32 l, hP.hLαv_pos l])
      (fun v hv => (hC.2.2.2.2.2.2.1 v hv).trans (min_le_right _ _)) hS.2.2.2.1 hS.2.2.2.2.1 hS.1 (hS.2.1.trans (by norm_num))
  let ρ_w (i : J_don) : ℝ := min (min (ρ_0 i) (ρ_max i)) (min (ρ_cap i) ((c_z (bOf i) / 16) * gap_α i))
  have hρw_pos (i : J_don) : 0 < ρ_w i :=
    lt_min (lt_min (hρ0_pos i) (hρmax0 i)) (lt_min (hSlot i).2.2.2.2.2.1 (mul_pos (by linarith [hP.hcz_pos (bOf i)]) (hgap_α i).1))
  have hρw_le0 (i : J_don) : ρ_w i ≤ ρ_0 i := (min_le_left _ _).trans (min_le_left _ _)
  have hρw_lecap (i : J_don) : ρ_w i ≤ ρ_cap i := (min_le_right _ _).trans (min_le_left _ _)
  choose A_out₀ hA_in hA_rim hA_4z hA_below hA_ownD using fun i => hBuild_i i (hρw_pos i) ((min_le_left _ _).trans (min_le_right _ _))
  have hOut₀_4zone : ∀ i : J_don, ∀ y ∈ (A_out₀ i).F '' cdx25B_annulus,
      let l := bOf i; let W_str := (Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv
      let H_don := (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap
      (∃ u' v : Euc 2, (Φ_l l).toEquiv (p2e ((zp i).1 + u', v)) ∈ Metric.ball (p2e ((x₀ l).1, 0)) (δ_far l) ∧
        (S1.ρ l).1 < ‖v‖ ∧ ‖v‖ ≤ R_mid l ∧ ‖u' - σ l ‖v‖ • φ_str l ((R i.1).num.offset i.2) v‖ ≤ 2 * ρ_w i ∧
        y = W_str (p2e ((zp i).1 + u', v)) ∧ y ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l) ∨
      ((∃ u' v : Euc 2, (Φ_l l).toEquiv (p2e (u', v)) ∈ Metric.ball (p2e ((x₀ l).1, 0)) (δ_W l) ∧
        R_mid l < ‖v‖ ∧ y = W_str (p2e (u', v))) ∧
        y ∈ H_don '' {w : Euc4 | ‖(e2p w).1‖ < 1 / 4 ∧ ‖(e2p w).2‖ < d_thin i}) ∨
      y ∈ H_don '' {w : Euc4 | r_res l ≤ ‖(e2p w).1‖ ∧ ‖(e2p w).1‖ ≤ r_exp i ∧ ‖(e2p w).2‖ < d_thin i} ∨
      y ∈ H_don '' {w : Euc4 | r_exp i ≤ ‖(e2p w).1‖ ∧ ‖(e2p w).1‖ ≤ 1 / 4 ∧ ‖(e2p w).2‖ ≤ 1} := fun i y hy => by
    let l := bOf i; have hρ0 := (S1.ρ l).2.1
    rcases hA_4z i y hy with ⟨u', v, hball, hv_ge, hv_le, hsh, hy_eq, hno⟩ | ⟨⟨u', v, hball, hv_gt, hy_eq⟩, hDT⟩ | hFar | hRim
    · left
      change ‖u' - σ l ‖v‖ • φ_str l ((R i.1).num.offset i.2) v‖ ≤ 2 * ρ_w i at hsh
      have hσ_bd := swP1MidJ_02D1_shearBump_mem_Icc (R_sync l) (R_mid l) ‖v‖
      have hφv : ‖σ l ‖v‖ • φ_str l ((R i.1).num.offset i.2) v‖ ≤ L_φ l * R_mid l := by
        rw [norm_smul, Real.norm_of_nonneg hσ_bd.1]
        have h1 := hφ_bd l _ (hα_ball i) v (mem_closedBall_zero_iff.mpr (hv_le.trans (hRmid_bd l).2.2))
        exact (mul_le_of_le_one_left (norm_nonneg _) hσ_bd.2).trans (h1.trans (mul_le_mul_of_nonneg_left hv_le (hP.hLφ_pos l).le))
      have hu'_bd : ‖(zp i).1 + u' - (x₀ l).1‖ ≤ δ₀ l := by
        have h1 := norm_add_le ((zp i).1 - (x₀ l).1) u'
        have h2 := norm_add_le (u' - σ l ‖v‖ • φ_str l ((R i.1).num.offset i.2) v) (σ l ‖v‖ • φ_str l ((R i.1).num.offset i.2) v)
        rw [sub_add_cancel] at h2; rw [show (zp i).1 - (x₀ l).1 + u' = (zp i).1 + u' - (x₀ l).1 by abel] at h1
        have hLR_far : L_φ l * R_mid l < δ_far l / 4 := by nlinarith [hRmid_far l, (hRmid_bd l).1, hρ0]
        have hzn : ‖(zp i).1 - (x₀ l).1‖ < δ_far l / 4 := hz_near_i i
        have hrc : ρ_cap i ≤ δ_far l / 16 := (hSlot i).2.2.2.2.2.2.1
        linarith [hρw_lecap i, (hClamp_δ l).1, hP.hδfar_pos l]
      have hΦeq := hΦ_eq_loc l ((zp i).1 + u') v hu'_bd hv_le
      exact ⟨u', v, by rwa [← hΦeq], by nlinarith [hRhi_gt1 i, hρ0], hv_le, hsh,
        by change y = (Qv.Q.S.whitney l).extMap ((Φ_l l).toEquiv _); rw [← hΦeq]; exact hy_eq, hno⟩
    · right; left
      let z := (Φ_str l).toEquiv (p2e (u', v)); let w := (Φ_l l).toEquiv.symm z
      have hz_snd : (e2p z).2 = v := by simp [z, hΦstr_snd l, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hw_snd : (e2p w).2 = v := by have h1 := (hCorner l).2.2.2.2.2.2.2.2.1 w; rw [Equiv.apply_symm_apply] at h1; rw [← h1, hz_snd]
      have hΦw : (Φ_l l).toEquiv (p2e ((e2p w).1, (e2p w).2)) = z := by rw [euc2ProdToEuc4_euc4ToEuc2Prod]; exact Equiv.apply_symm_apply _ _
      exact ⟨⟨(e2p w).1, (e2p w).2, by rwa [hΦw], by rwa [hw_snd],
        by change y = (Qv.Q.S.whitney l).extMap ((Φ_l l).toEquiv _); rw [hΦw]; exact hy_eq⟩, hDT⟩
    · right; right; left; rw [hP.hr_eq l]; exact hFar
    · right; right; right; exact hRim
  have hRet_sub (l : Qv.Q.S.κ) : swFinalOutEnv_retCyl Qv l (x₀ l) (2 * δ₀ l) (S1.ρ l).1 ⊆ S1.B.swarmRetainedBase S1.ρ l :=
    (swFinalOutEnv_retCyl_at_rho_clear_all hGood l (x₀ l) (by linarith [hS2B_band l, (S1.B.a_room l).1, (hCorner l).1])
      (fun j => by linarith [((S1.δ l).2 j).2, hS2B_punc l j, (hCorner l).1])).1
  have hOut₀_sub_Kslot (i : J_don) : (A_out₀ i).F '' cdx25B_annulus ⊆ K_out_slot i :=
    swFinalInstC_4zone_sub_Kslot hGood i (hρw_lecap i) ((hSlot i).2.1.trans (by norm_num)) (hSlot i).2.2.2.2.1
      (hCorner (bOf i)).2.2.2.2.2.2.2.2.1 (hRet_sub _) (hRetCyl _ (R_mid _) (hRmid_le_32 _))
      (fun u' hu' v hv1 hv2 => (hCyl_clear _ u' hu' v hv1 hv2).2.2.2.2.2.2.1 i rfl) (hKslot_contains i) (hOut₀_4zone i)
  have hCyl_ballFar (i : J_don) :=
    swFinalInstC_cyl_ballFar (S1 := S1) (bOf i) (r_u_c := r_u_c i) (R_max_c := R_max_c i)
      (hCorner _).2.2.2.1 (hClamp_δ _).1 (hS2B_band _) (hRmid_bd _).2.2
      (by have h := hRmid_far (bOf i); nlinarith [hP.hLφ_pos (bOf i), (hRmid_bd (bOf i)).1, (S1.ρ (bOf i)).2.1])
      (hz_near_i i) (hSlot i).2.2.2.2.2.2.1
      (by dsimp only [r_u_c]; linarith [hρ0_le_cap i, min_le_right (r_u_ceil i - ρ_0 i) (ρ_cap i)])
      (hRmc_lt_sync i) (fun v hv => ((hCorner _).2.2.2.2.2.2.1 v hv).trans (min_le_right _ _)) (hCorner _).2.2.2.2.2.2.2.2.2
  have hShell (i : J_don) :=
    swFinalInstC_shell_sub_Kslot_Uslot_thinD (sep := sep) (G := G) (R := R) (CA_ext := CA_ext) (CB_ext := CB_ext) i
      (hCorner _).2.2.2.1 (hClamp_δ _).1 (hS2B_band _) (hCorner _).2.2.2.2.2.1 (hz_near_i i)
      (hSlot i).2.2.2.2.2.1 (hSlot i).2.2.2.2.2.2.1 (hSlot i).2.2.2.2.2.2.2 (hρ0_le_cap i) (hR0_gt1 i) (hRhi_lt_sync i)
      (fun v hv => ((hCorner _).2.2.2.2.2.2.1 v hv).trans (min_le_left _ _))
      (hCorner _).2.2.2.2.2.2.2.1 (hCorner _).2.2.2.2.2.2.2.2.2 (hKslot_contains i)
      (fun u' hu' v hv1 hv2 => let h := hCyl_clear _ u' hu' v hv1 hv2; ⟨h.2.1 i rfl, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
  refine swFinalInstC_step3Pack_of_rawIn_and_4zoneOut hFull hGood x₀ δ₀ δ_W δ_far ε_post R_mid c_z L_αv
    Φ_l φ_str σ K_out_slot K_out_env Z_out_env C u δ flipW_eff b_pole b_u ρ_0 R_0 r_u_ceil δ_ceil A_in₀
    R_hi r_u_c R_max_c ρ_w d_thin r_exp (fun i => b_q_qv (bOf i)) (fun i => b_w_base (bOf i) == (flipW_eff i == b_pole i)) A_out₀
    hK_sub_Z hKslot_sub_Kenv hKslot_pw hBase_lf hBase_clear_Zout hB₀ hρ0_pos hR0_gt1 hRhi_gt hρw_pos hρw_le0
    (fun i => by dsimp only [r_u_c]; linarith [lt_min (sub_pos.mpr (hρ0_lt_ceil i)) (hSlot i).2.2.2.2.2.1])
    (fun i => by dsimp only [r_u_c]; linarith [min_le_left (r_u_ceil i - ρ_0 i) (ρ_cap i), hρ0_lt_ceil i])
    (fun i => by dsimp only [R_hi, R_max_c]; nlinarith [hmin_pos i, (S1.ρ (bOf i)).2.1])
    (fun i => by dsimp only [R_max_c]; nlinarith [min_le_left (δ_ceil i) (ε_post (bOf i) / 4), hδc_pos i, (S1.ρ (bOf i)).2.1])
    hIn₀_poleRim hIn₀_cylCeiling hIn₀_disj_otherKslot hIn₀_disj_ownAbove hP.hcz_pos (fun l => (hP.hLαv_pos l).le)
    (fun l => ⟨hP.hδfar_le l, (hClamp_δ l).2⟩) (fun l => (hCorner l).2.2.2.2.2.2.2.2.1) hInjW hRmid_bd
    (fun l => by have := hP.hcz_bd l; nlinarith [hRmid_le_32 l, hP.hLαv_pos l])
    (fun l t => swP1MidJ_02D1_shearBump_mem_Icc _ _ t)
    (fun l i j v hi hj hv => hφ_lip l _ (hi ▸ hα_ball i) _ (hj ▸ hα_ball j) v (mem_closedBall_zero_iff.mpr hv))
    hRetGuard hCyl_clear (fun i j hij => swFinalInstC_cz_sep_sameBase hcz_sep (hα_lt i) (hα_lt j) hij)
    (fun i j hij hbase => by
      have hne := (swFinal03_sameBase_offset_and_pole_ne hGood hij hbase).2.2
      have hpos : 0 < |(R i.1).num.offset i.2 - (R j.1).num.offset j.2| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hgi := (hgap_α i).2 j hij hbase
      have hgj : gap_α j ≤ |(R i.1).num.offset i.2 - (R j.1).num.offset j.2| := by rw [abs_sub_comm]; exact (hgap_α j).2 i hij.symm hbase.symm
      have hwi : ρ_w i ≤ (c_z (bOf i) / 16) * gap_α i := (min_le_right _ _).trans (min_le_right _ _)
      have hwj : ρ_w j ≤ (c_z (bOf i) / 16) * gap_α j := by rw [hbase]; exact (min_le_right _ _).trans (min_le_right _ _)
      nlinarith [hP.hcz_pos (bOf i)])
    (fun i => let h := hSlot i; ⟨h.1, h.2.1, h.2.2.1⟩)
    (fun i => let h := hSlot i; ⟨by rw [hP.hr_eq]; linarith [hP.hrunell_pos (bOf i), h.2.2.2.1], h.2.2.2.2.1,
      fun k j => (hStage1Tori k j).mono_left ((hKenv_rim i).trans (hK_sub_Z i))⟩)
    (fun i q => by
      let l := bOf i; have hS := hSlot i; have hC := hCorner l; have hρ0 := (S1.ρ l).2.1; rw [hA_in i q]
      have hu : ‖(zp i).1 + ρ_w i • tgReflY2D (flipW_eff i) (tgReflX2D (b_pole i) q.1.2.1) - (x₀ l).1‖ ≤ δ₀ l := by
        set vec := ρ_w i • tgReflY2D (flipW_eff i) (tgReflX2D (b_pole i) q.1.2.1)
        have h1 := norm_add_le ((zp i).1 - (x₀ l).1) vec
        rw [show (zp i).1 - (x₀ l).1 + vec = (zp i).1 + vec - (x₀ l).1 by abel] at h1
        have h2 : ‖vec‖ ≤ ρ_w i := by
          dsimp only [vec]; rw [norm_smul, Real.norm_of_nonneg (hρw_pos i).le, swFinalInstC_norm_tgReflY2D, swFinalInstC_norm_tgReflX2D]
          exact mul_le_of_le_one_right (hρw_pos i).le (mem_closedBall_zero_iff.mp q.1.2.2)
        linarith [hz_near_i i, hρw_lecap i, hS.2.2.2.2.2.2.1, (hClamp_δ l).1]
      have hv : ‖(R_hi i * (S1.ρ l).1) • q.1.1.1‖ ≤ R_mid l := by
        have hq1 : ‖(q.1.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.1.2
        have hpos : 0 ≤ R_hi i * (S1.ρ l).1 := by nlinarith [hRhi_gt1 i, hρ0]
        rw [norm_smul, Real.norm_of_nonneg hpos]
        exact (mul_le_of_le_one_right hpos hq1).trans (by dsimp only [R_mid]; nlinarith [hRhi_lt_sync i, hC.2.2.2.1, hρ0])
      change (Qv.Q.S.whitney l).extMap ((Φ_str l).toEquiv _) = (Qv.Q.S.whitney l).extMap ((Φ_l l).toEquiv _)
      rw [hΦ_eq_loc l _ _ hu hv])
    (fun x j q => hA_rim (swFinalGroupF_slot Sel x j) q) hA_ownD hOut₀_4zone hOut₀_sub_Kslot
    (fun i => by
      let l := bOf i; have hC := hCorner l; have hS := hSlot i; have hρ0 := (S1.ρ l).2.1
      exact swFinalInstC_out4zone_disj_ownLow hGood i (x₀ l) (δ₀ l) (δ_W l) (δ_far l) (ε_post l) (R_mid l) (R_0 i)
        (R_hi i * (S1.ρ l).1) (d_thin i) (r_exp i) (a_k l) (Φ_l l) (A_out₀ i) hC.1 (hP.hδfar_le l)
        (mul_lt_mul_of_pos_right (hRhi_gt i) hρ0) (by linarith [hR0_lt_eps i, hC.2.2.2.1])
        (by linarith [hS2B_band l, (S1.B.a_room l).1, hC.1])
        (fun j => by linarith [((S1.δ l).2 j).2, hS2B_punc l j, hC.1]) hC.2.2.2.2.2.2.2.2.1 hC.2.2.2.2.2.2.2.2.2
        (fun v hv => (hC.2.2.2.2.2.2.1 v hv).trans (min_le_left _ _))
        (fun R_c hRc => hRetCyl l R_c (hRc.trans (hRmid_le_32 l)))
        (fun u' hu' v hv1 hv2 => (hCyl_clear l u' hu' v hv1 hv2).2.2.2.2.2.2.1 i rfl)
        (hS.2.1.trans (by norm_num)) (by rw [hP.hr_eq]; linarith [hP.hrunell_pos l, hS.2.2.2.1]) hS.2.2.2.2.1
        (fun y hy => by
          rcases hOut₀_4zone i y hy with ⟨u', v, hball, _, hv_le, _, rfl, _⟩ | ⟨⟨u', v, hball, hv_gt, rfl⟩, _⟩ | hFar | hRim
          · left; refine ⟨p2e ((zp i).1 + u', v), hball, ?_, by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hv_le, rfl⟩
            by_contra hlt; push Not at hlt
            exact hA_below i ((Φ_l l).toEquiv (p2e ((zp i).1 + u', v))) hball (by rw [hC.2.2.2.2.2.2.2.2.1]; exact hlt) hy
          · right; left; exact hRetCyl l (R_mid l) (hRmid_le_32 l) ((Φ_l l).toEquiv (p2e (u', v))) hball
              (by rw [hC.2.2.2.2.2.2.2.2.1, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv_gt)
          · right; right; left; exact hFar
          · right; right; right; exact hRim))
    (fun i z hz hv_lt => hA_below i ((Φ_l (bOf i)).toEquiv z) (hCyl_ballFar i z hz).1
      (by rw [(hCorner (bOf i)).2.2.2.2.2.2.2.2.1]; exact hv_lt))
    (fun i z hz => ⟨Metric.ball_subset_ball (hP.hδfar_le _) (hCyl_ballFar i z hz).1, (hCyl_ballFar i z hz).2⟩)
    (fun i => (hShell i).1) (fun i => (hShell i).2.1) (fun i => (hShell i).2.2)

end Step3Pre99BBridge

#print axioms Poincare4DModern.Core.swFinalInstC_step3Pack_of_99BData

end Poincare4DModern.Core
