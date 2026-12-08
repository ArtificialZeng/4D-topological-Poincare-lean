/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_03_CanonicalQvParamsAndPoleData4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_OutEnv_StaticPoleBoxEnvelope4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_03B_OwnProbeAndGraphShear4D
import Batteries.Tactic.OpenPrivate

/-!
# Endgame Frozen Named Backbone (`SwFinal_04`): Shared `def` Witnesses + `W_str` + `ε_post` + `K_low_static`
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_04_FrozenNamedBackbone4D`)

Freezes ONE shared canonical backbone (`swFinal04_pack`, zero `Type`-`structure` `noConfusion`) into
named projections (`swFinal04_oc/probe/S1/sep/G/Sel/R/CA/CB/g/slot/owner/N_br/U_base_req/U_slot_req/z_p`),
plus `#521` Catch #1 (`swFinal04_Φ_str`, `swFinal04_W_str`), Catch #2 (`swFinal04_ε_post`, `swFinal04_R_hi_cap/R_sync/R_mid`),
and `#520` static envelopes (`swFinal04_ρ_cap`, `swFinal04_K_cyl_full`, `swFinal04_K_low_static`).
Strictly `[propext, Classical.choice, Quot.sound]`.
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

open private partnerBase_finite from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D
open private s2b_ownNeckSlab_isClosed from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_03B_OwnProbeAndGraphShear4D

/-- Pure-`Qv` parameter & graph-shear tuple (zero `Type`-`structure` `noConfusion`). -/
abbrev SwFinal04Qv (κ : Type) : Type :=
  (κ → (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ)) ×
  (κ → ClosedD2 × Bool × Bool) ×
  (κ → ℝ → Euc 2 → Euc 2) ×
  (κ → ℝ × ℝ) ×
  (κ → Euc 2 → Euc 2)

abbrev SwFinal04Qv.r_res {κ} (q : SwFinal04Qv κ) (l : κ) := (q.1 l).1.1
abbrev SwFinal04Qv.ρ_user {κ} (q : SwFinal04Qv κ) (l : κ) := (q.1 l).1.2.1
abbrev SwFinal04Qv.cut_extra {κ} (q : SwFinal04Qv κ) (l : κ) := (q.1 l).1.2.2.1
abbrev SwFinal04Qv.α_cut {κ} (q : SwFinal04Qv κ) (l : κ) := (q.1 l).1.2.2.2
abbrev SwFinal04Qv.r_pole {κ} (q : SwFinal04Qv κ) (l : κ) := (q.1 l).2.1.1
abbrev SwFinal04Qv.R_col {κ} (q : SwFinal04Qv κ) (l : κ) := (q.1 l).2.1.2.1
abbrev SwFinal04Qv.r_unell {κ} (q : SwFinal04Qv κ) (l : κ) := (q.1 l).2.1.2.2.1
abbrev SwFinal04Qv.δ_W {κ} (q : SwFinal04Qv κ) (l : κ) := (q.1 l).2.1.2.2.2
abbrev SwFinal04Qv.δ_far {κ} (q : SwFinal04Qv κ) (l : κ) := (q.1 l).2.2.1
abbrev SwFinal04Qv.c_z {κ} (q : SwFinal04Qv κ) (l : κ) := (q.1 l).2.2.2.1
abbrev SwFinal04Qv.L_φ {κ} (q : SwFinal04Qv κ) (l : κ) := (q.1 l).2.2.2.2.1
abbrev SwFinal04Qv.L_αv {κ} (q : SwFinal04Qv κ) (l : κ) := (q.1 l).2.2.2.2.2
abbrev SwFinal04Qv.x_l {κ} (q : SwFinal04Qv κ) (l : κ) := (q.2.1 l).1
abbrev SwFinal04Qv.b_q {κ} (q : SwFinal04Qv κ) (l : κ) := (q.2.1 l).2.1
abbrev SwFinal04Qv.b_w_base {κ} (q : SwFinal04Qv κ) (l : κ) := (q.2.1 l).2.2
abbrev SwFinal04Qv.φ_cut {κ} (q : SwFinal04Qv κ) := q.2.2.1
abbrev SwFinal04Qv.δ₀ {κ} (q : SwFinal04Qv κ) (l : κ) := (q.2.2.2.1 l).1
abbrev SwFinal04Qv.ρ_graph {κ} (q : SwFinal04Qv κ) (l : κ) := (q.2.2.2.1 l).2
abbrev SwFinal04Qv.a_k {κ} (q : SwFinal04Qv κ) := q.2.2.2.2

section FrozenBackbone

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-! ## Section 1: `Prop` Invariants, `Sigma`-Pack & Named `def`/`abbrev` Projections -/

/-- Complete `Prop`-valued invariants of the frozen canonical backbone. -/
structure SwFinal04Props
    (qv : SwFinal04Qv Qv.Q.S.κ)
    (oc : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) (Z_res : Set M)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G) (R : Bool → CdxAstraV3BDonorFamily Sel)
    (CA : ∀ i : Bool × S2BPuncIdx Sel, SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
    (CB : ∀ i : Bool × S2BPuncIdx Sel, SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
    (b_clif : Qv.Q.S.κ → ℝ) : Prop where
  hP : SwFinal03MidJ02DQvParams (Qv := Qv) qv.r_res qv.ρ_user qv.cut_extra qv.α_cut
    qv.r_pole qv.R_col qv.r_unell qv.δ_W qv.δ_far qv.c_z qv.L_φ qv.L_αv
  hGood : SwFinalCanonical08F2Good qv.r_res qv.ρ_user qv.cut_extra oc probe ε S1 sep Z_res G Sel R CA CB b_clif
  hW_inj : ∀ l, InjOn (Qv.Q.S.whitney l).extMap (ball (euc2ProdToEuc4 ((qv.x_l l).1, 0)) (qv.δ_W l))
  hCornerOpen : ∀ l, (Qv.Q.S.whitney l).extMap '' closedBall (euc2ProdToEuc4 ((qv.x_l l).1, 0)) (qv.δ_far l) ⊆
    (Qv.Q.cornerChart l).chart.imgOpenBall
  hφ_bd : ∀ l, ∀ α ∈ ball (0 : ℝ) (qv.α_cut l), ∀ v ∈ closedBall (0 : Euc 2) 1, ‖qv.φ_cut l α v‖ ≤ qv.L_φ l * ‖v‖
  hφ_lip : ∀ l, ∀ α₁ ∈ ball (0 : ℝ) (qv.α_cut l), ∀ α₂ ∈ ball (0 : ℝ) (qv.α_cut l),
    ∀ v ∈ closedBall (0 : Euc 2) 1, ‖qv.φ_cut l α₁ v - qv.φ_cut l α₂ v‖ ≤ qv.L_αv l * |α₁ - α₂| * ‖v‖
  hδ₀_pos : ∀ l, 0 < qv.δ₀ l
  hδfar_le_2δ₀ : ∀ l, qv.δ_far l ≤ 2 * qv.δ₀ l
  hρg_pos : ∀ l, 0 < qv.ρ_graph l
  hρg_le : ∀ l, qv.ρ_graph l ≤ 1 / 2
  hρu_lt_ρg : ∀ l, (3 / 2 : ℝ) * qv.ρ_user l < qv.ρ_graph l
  hx_band : ∀ l, ‖(qv.x_l l).1‖ + 4 * qv.δ₀ l < Qv.Q.bandStart l
  hx_punc : ∀ l (j : Fin (S1.C l).g), (S1.C l).radiusMax j + 4 * qv.δ₀ l < ‖(qv.x_l l).1 - (S1.C l).u j‖
  hak_cd : ∀ l, ContDiff ℝ ∞ (qv.a_k l)
  hak_0 : ∀ l, qv.a_k l 0 = (qv.x_l l).1
  hak_small : ∀ l (v : Euc 2), ‖v‖ ≤ (3 / 2 : ℝ) * qv.ρ_user l → ‖qv.a_k l v - (qv.x_l l).1‖ ≤ qv.δ_far l / 8
  hGraph : ∀ l (u v : Euc 2), ‖u‖ ≤ 1 → ‖v‖ ≤ qv.ρ_graph l →
    ((Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, v)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l ↔ u = qv.a_k l v)
  hz_near : ∀ i : Bool × S2BPuncIdx Sel,
    ‖(swFinal03_z_p R i).1 - (qv.x_l (cdxAstra25_partnerBase Sel i.2)).1‖ < qv.δ_far (cdxAstra25_partnerBase Sel i.2) / 8
  hcz_sep : ∀ (i j : Bool × S2BPuncIdx Sel), cdxAstra25_partnerBase Sel i.2 = cdxAstra25_partnerBase Sel j.2 →
    qv.c_z (cdxAstra25_partnerBase Sel i.2) * |(R i.1).num.offset i.2 - (R j.1).num.offset j.2| ≤
      ‖(swFinal03_z_p R i).1 - (swFinal03_z_p R j).1‖
  hMidJ_build : ∀ (l : Qv.Q.S.κ) {α w_don : ℝ}, 0 < α → α < qv.α_cut l →
    ∀ (hw0 : 0 < w_don), w_don ≤ α / 8 → ∀ (hα16 : |α| ≤ 1 / 16) (hw32 : w_don ≤ 1 / 32)
    (T_don : SwarmV5.SwarmLiftedParallelTorus Qv l false α w_don hα16 hw0 hw32)
    (z_α : ClosedD2), (Qv.Q.S.whitney l).core z_α = T_don.torusMap (torusChordMap 0) →
    ∀ (flipW b_pole : Bool) {R_in R_sync R_mid d_thin : ℝ},
    0 < R_in → R_in < R_sync → R_sync < R_mid → R_mid < qv.R_col l →
    (1 + qv.L_φ l) * R_mid < qv.δ_far l / 4 → 0 < d_thin → d_thin ≤ 1 →
    let F_don := T_don.torusMap ∘ torusNormalScale (1 / 2); let H_don := F_don ∘ torusChordMap
    ∃ ρ_max : ℝ, 0 < ρ_max ∧ ∀ {ρ_w : ℝ}, 0 < ρ_w → ρ_w ≤ ρ_max →
      ∃ A_out : Cdx25B2RegularAnnulus M,
        (∀ q : attachingRegion, A_out.F (handleToEuc4 q.1) = (Qv.Q.S.whitney l).extMap
          (euc2ProdToEuc4 (z_α.1 + ρ_w • tgReflY2D flipW (tgReflX2D b_pole q.1.2.1), R_in • q.1.1.1))) ∧
        (∀ q : attachingRegion, A_out.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          H_don (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (qv.b_q l) q.1.1.1,
            tgReflX2D (qv.b_w_base l == (flipW == b_pole)) q.1.2.1))) ∧
        (∀ y ∈ A_out.F '' cdx25B_annulus,
          (∃ u v : Euc 2, R_in ≤ ‖v‖ ∧ ‖v‖ ≤ R_mid ∧
            ‖u - swP1MidJ_02D1_shearBump R_sync R_mid ‖v‖ • qv.φ_cut l α v‖ ≤ 2 * ρ_w ∧
            y = (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (z_α.1 + u, v))) ∨
          (y ∈ H_don '' {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ < d_thin} ∨
           y ∈ H_don '' {w : Euc4 | qv.r_res l ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
             ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1})) ∧
        (∀ z ∈ ball (euc2ProdToEuc4 ((qv.x_l l).1, 0)) (qv.δ_far l),
          ‖(euc4ToEuc2Prod z).2‖ < R_in → (Qv.Q.S.whitney l).extMap z ∉ A_out.F '' cdx25B_annulus) ∧
        Disjoint (A_out.F '' cdx25B_openAnnulus) (F_don '' modelPuncturedTorus4D)

/-- Non-dependent pure-`Qv` + Stage-1 tuple (zero `Type`-`structure` `noConfusion`, zero dependent `Sigma`). -/
abbrev Sw04G1 (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv) : Type :=
  SwFinal04Qv Qv.Q.S.κ × Sub24OutwardCaps Qv hLift × Sub24ForeignBaseProbe Qv hLift ×
  (SwarmV5.SwarmV4CapLabel Qv → ℝ) × SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift × Set M × (Qv.Q.S.κ → ℝ)

private def Sw04Tail5
    (qv : SwFinal04Qv Qv.Q.S.κ) (oc : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) (Z_res : Set M)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G) (R : Bool → CdxAstraV3BDonorFamily Sel)
    (b_clif : Qv.Q.S.κ → ℝ) : Prop :=
  ∃ cab : (∀ i : Bool × S2BPuncIdx Sel, SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)) ×
    (∀ i : Bool × S2BPuncIdx Sel, SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)),
    SwFinal04Props qv oc probe ε S1 sep Z_res G Sel R cab.1 cab.2 b_clif

private def Sw04Tail4
    (qv : SwFinal04Qv Qv.Q.S.κ) (oc : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) (Z_res : Set M)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G) (b_clif : Qv.Q.S.κ → ℝ) : Prop :=
  ∃ R : Bool → CdxAstraV3BDonorFamily Sel, Sw04Tail5 qv oc probe ε S1 sep Z_res G Sel R b_clif

private def Sw04Tail3
    (qv : SwFinal04Qv Qv.Q.S.κ) (oc : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) (Z_res : Set M)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)) (b_clif : Qv.Q.S.κ → ℝ) : Prop :=
  ∃ Sel : Extra05EPunctureSelection G, Sw04Tail4 qv oc probe ε S1 sep Z_res G Sel b_clif

private def Sw04Tail2
    (qv : SwFinal04Qv Qv.Q.S.κ) (oc : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) (Z_res : Set M) (b_clif : Qv.Q.S.κ → ℝ) : Prop :=
  ∃ G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep),
    Sw04Tail3 qv oc probe ε S1 sep Z_res G b_clif

private def Sw04Tail1
    (qv : SwFinal04Qv Qv.Q.S.κ) (oc : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (Z_res : Set M) (b_clif : Qv.Q.S.κ → ℝ) : Prop :=
  ∃ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1,
    Sw04Tail2 qv oc probe ε S1 sep Z_res b_clif

private lemma sw04_chord0 {l : Qv.Q.S.κ} {α w : ℝ} (hα : |α| ≤ 1 / 16) (hw0 : 0 < w) (hw : w ≤ 1 / 32)
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l false α w hα hw0 hw) :
    T.torusMap (torusChordMap 0) = (Qv.Q.cornerChart l).chart.scaledEmbed
      (WithLp.toLp 2 ![1 + Real.sin α / 64, 0, 1 - Real.sin α / 64, 0]) := by
  have h0 : torusChordMap (0 : Euc4) = torusThickMap torusBaseE0 torusBaseE0 0 := by
    unfold torusChordMap
    rw [show euc4ToEuc2Prod (0 : Euc4) = (0, 0) from Prod.ext (by ext i; fin_cases i <;> simp [euc4ToEuc2Prod])
      (by ext i; fin_cases i <;> simp [euc4ToEuc2Prod])]
    simp [chordS1, torusBaseE0]
  rw [T.torusMap_eq, h0, swarmParTorusMap_puncture_center false hα hw0 hw]

private lemma sw04_nprod (u v : Euc 2) : ‖euc2ProdToEuc4 (u, v)‖ ≤ ‖u‖ + ‖v‖ := by
  have hsq : ‖euc2ProdToEuc4 (u, v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
  nlinarith [hsq, norm_nonneg u, norm_nonneg v, norm_nonneg (euc2ProdToEuc4 (u, v))]

/-- Unconditional existence of the canonical frozen backbone. -/
theorem swFinal04_exists (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    ∃ g1 : Sw04G1 η_fill Qv hLift,
      Sw04Tail1 g1.1 g1.2.1 g1.2.2.1 g1.2.2.2.1 g1.2.2.2.2.1 g1.2.2.2.2.2.1 g1.2.2.2.2.2.2 := by
  classical
  obtain ⟨r_res₀, _, α_cut, x_l, r_pole, R_col, r_unell, δ_W, δ_far₀, c_z, L_φ, L_αv,
      b_q, b_w_base, φ_cut, hr0_spec, _, hCut0, hProp, hBuild₀⟩ :=
    swP1MidJ_02D_pureQv_params_for_04A Qv hLift hEx.toFull
  choose x₀ δ₀ ρ_graph a_k hx₀_eq _ _ hδ₀0 hρg0 hρg_le hx₀_band hx₀_punc hak_cd hak_0 _ hGraph using
    fun l : Qv.Q.S.κ => s2b_exactNeck_local_graph_in_whitney Qv hLift l
  have hx_eq (l : Qv.Q.S.κ) : x_l l = x₀ l := by
    obtain ⟨v, _, _, _, huni⟩ := Qv.Q.private_hit_room l
    exact (congrArg Prod.snd (huni l (x_l l) (hProp l).1)).trans (congrArg Prod.snd (huni l (x₀ l) (hx₀_eq l))).symm
  have hrcorn_ex (l : Qv.Q.S.κ) : ∃ r_c : ℝ, 0 < r_c ∧
      (Qv.Q.S.whitney l).extMap '' closedBall (euc2ProdToEuc4 ((x_l l).1, 0)) r_c ⊆ (Qv.Q.cornerChart l).chart.imgOpenBall := by
    obtain ⟨_, _, hq_cl, _⟩ := Qv.Q.body_transverse l
    have hpt : (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 ((x_l l).1, 0)) ∈ (Qv.Q.cornerChart l).chart.imgOpenBall := by
      have hW : (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 ((x_l l).1, 0)) = Qv.Q.q l :=
        ((Qv.Q.S.whitney l).extMap_eq (x_l l, ⟨0, mem_closedBall_self zero_le_one⟩)).trans (hProp l).1
      rw [hW, hq_cl]
      refine ⟨(Qv.Q.cornerChart l).chart.scaledAffine (DiffTop.cliffordParam 1 (0, 0)), ?_, rfl⟩
      rw [mem_ball, dist_eq_norm, SmoothChart4D.scaledAffine, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg (Qv.Q.cornerChart l).chart.scale_pos.le]
      have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [DiffTop.cliffordParam]; norm_num
      have hlt4 : ‖DiffTop.cliffordParam 1 (0, 0)‖ < 4 := by nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
      nlinarith [(Qv.Q.cornerChart l).scale_four, (Qv.Q.cornerChart l).chart.scale_pos]
    obtain ⟨r_b, hrb0, hrb⟩ := Metric.isOpen_iff.mp
      ((Qv.Q.cornerChart l).chart.isOpen_imgOpenBall.preimage (Qv.Q.S.whitney l).contMDiff_extMap.continuous) _ hpt
    exact ⟨r_b / 2, half_pos hrb0, by rintro _ ⟨_, hz, rfl⟩; exact hrb (closedBall_subset_ball (half_lt_self hrb0) hz)⟩
  choose r_corn hrcorn0 hrcorn_sub using hrcorn_ex
  let δ_far : Qv.Q.S.κ → ℝ := fun l => min (δ_far₀ l) (min (2 * δ₀ l) (r_corn l))
  have hδfar0 (l : Qv.Q.S.κ) : 0 < δ_far l := lt_min (hProp l).2.2.2.2.2.1 (lt_min (by linarith [hδ₀0 l]) (hrcorn0 l))
  have hδfar_le0 (l : Qv.Q.S.κ) : δ_far l ≤ δ_far₀ l := min_le_left _ _
  have hδfar_2δ₀ (l : Qv.Q.S.κ) : δ_far l ≤ 2 * δ₀ l := (min_le_right _ _).trans (min_le_left _ _)
  have hδfar_corn (l : Qv.Q.S.κ) : δ_far l ≤ r_corn l := (min_le_right _ _).trans (min_le_right _ _)
  have hρak_ex (l : Qv.Q.S.κ) : ∃ ρ_ak : ℝ, 0 < ρ_ak ∧ ∀ v : Euc 2, ‖v‖ ≤ ρ_ak → ‖a_k l v - (x_l l).1‖ ≤ δ_far l / 8 := by
    obtain ⟨r_a, hra0, hra⟩ := Metric.continuousAt_iff.mp (hak_cd l).continuous.continuousAt (δ_far l / 8) (by linarith [hδfar0 l])
    refine ⟨r_a / 2, half_pos hra0, fun v hv => ?_⟩
    have h1 := hra (show dist v 0 < r_a by rw [dist_zero_right]; linarith)
    rw [dist_eq_norm, hak_0 l, ← hx_eq l] at h1; exact h1.le
  choose ρ_ak hρak0 hρak_bd using hρak_ex
  have hαnear_ex (l : Qv.Q.S.κ) : ∃ α_n : ℝ, 0 < α_n ∧ α_n ≤ α_cut l ∧
      ∀ (α : ℝ), 0 < α → α < α_n → ∀ (hα16 : |α| ≤ 1 / 16) {w : ℝ} (hw0 : 0 < w) (hw32 : w ≤ 1 / 32)
        (T : SwarmV5.SwarmLiftedParallelTorus Qv l false α w hα16 hw0 hw32) (z_α : ClosedD2),
        (Qv.Q.S.whitney l).core z_α = T.torusMap (torusChordMap 0) → ‖z_α.1 - (x_l l).1‖ < δ_far l / 8 := by
    let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    let K_out : Set M := (Qv.Q.S.whitney l).core '' {u : ClosedD2 | δ_far l / 8 ≤ ‖u.1 - (x_l l).1‖}
    have hKout_cl : IsClosed K_out :=
      ((isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)).isCompact.image
        (Qv.Q.S.whitney l).core.continuous).isClosed
    have hq_not : Qv.Q.q l ∉ K_out := by
      rintro ⟨u, hu, heq⟩; obtain ⟨v, _, _, _, huni⟩ := Qv.Q.private_hit_room l
      have hu_eq : u = x_l l := (congrArg Prod.snd (huni l u heq)).trans (congrArg Prod.snd (huni l (x_l l) (hProp l).1)).symm
      simp only [mem_ofPred_eq, hu_eq, sub_self, norm_zero] at hu; linarith [hδfar0 l]
    let g : ℝ → Euc4 := fun α => WithLp.toLp 2 ![1 + Real.sin α / 64, 0, 1 - Real.sin α / 64, 0]
    have hg_cont : Continuous g := (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun k => by
      fin_cases k
      · exact continuous_const.add (Real.continuous_sin.div_const 64)
      · exact continuous_const
      · exact continuous_const.sub (Real.continuous_sin.div_const 64)
      · exact continuous_const)
    have hg_b4 : ∀ α, g α ∈ closedBall (0 : Euc4) 4 := fun α => by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖g α‖ ^ 2 = (1 + Real.sin α / 64) ^ 2 + (1 - Real.sin α / 64) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [g, Real.norm_eq_abs, sq_abs]
      nlinarith [Real.sin_sq_le_one α, norm_nonneg (g α)]
    have hcg0 : (Qv.Q.cornerChart l).chart.scaledEmbed (g 0) = Qv.Q.q l := by
      obtain ⟨_, _, hq_cl, _⟩ := Qv.Q.body_transverse l
      rw [show g 0 = DiffTop.cliffordParam 1 (0, 0) by ext k; fin_cases k <;> simp [g, DiffTop.cliffordParam], hq_cl]
    obtain ⟨r_a, hra0, hra⟩ := Metric.isOpen_iff.mp (hKout_cl.isOpen_compl.preimage
      (((Qv.Q.cornerChart l).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le).comp_continuous hg_cont hg_b4))
      0 (by simpa only [mem_preimage, mem_compl_iff, Function.comp_apply, hcg0] using hq_not)
    refine ⟨min r_a (α_cut l), lt_min hra0 (hCut0 l).1, min_le_right _ _, fun α hα0 hαlt hα16 w hw0 hw32 T z_α hhit => ?_⟩
    by_contra hge; push Not at hge
    exact hra (by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hα0]; exact hαlt.trans_le (min_le_left _ _))
      ⟨z_α, hge, hhit.trans (sw04_chord0 hα16 hw0 hw32 T)⟩
  choose α_near hαn0 hαn_le hαn_spec using hαnear_ex
  let r_res : Qv.Q.S.κ → ℝ := fun l => r_unell l / 2
  let ρ_user : Qv.Q.S.κ → ℝ := fun l =>
    min (min (1 / 4 : ℝ) (min (ρ_graph l / 2) (ρ_ak l / 2)))
      ((1 / 2 : ℝ) * min (min (R_col l) (c_z l / (4 * L_αv l))) (δ_far l / (8 * (1 + L_φ l))))
  let cut_extra : Qv.Q.S.κ → ℝ := fun l => α_near l / 2
  have hP0 := swFinal03_tighten_midJ02D_qvParams (Qv := Qv) (fun l => (hCut0 l).1) (fun l => (hCut0 l).2)
    (fun l => (hProp l).2.1) (fun l => (hProp l).2.2.1) (fun l => (hProp l).2.2.2.1) (fun l => (hProp l).2.2.2.2.1)
    hδfar0 (fun l => (hδfar_le0 l).trans (hProp l).2.2.2.2.2.2.1)
    (fun l => (hProp l).2.2.2.2.2.2.2.1) (fun l => (hProp l).2.2.2.2.2.2.2.2.1) (fun l => (hProp l).2.2.2.2.2.2.2.2.2.1)
  have hρ_p0 (l : Qv.Q.S.κ) : ρ_user l ≤ min (1 / 4 : ℝ)
      ((1 / 2 : ℝ) * min (min (R_col l) (c_z l / (4 * L_αv l))) (δ_far l / (8 * (1 + L_φ l)))) :=
    le_min ((min_le_left _ _).trans (min_le_left _ _)) (min_le_right _ _)
  have hP : SwFinal03MidJ02DQvParams (Qv := Qv) r_res ρ_user cut_extra α_cut r_pole R_col r_unell
      δ_W δ_far c_z L_φ L_αv := {
    hr_pos := hP0.hr_pos, hr_le := hP0.hr_le, hr_eq := hP0.hr_eq
    hρ_pos := fun l => lt_min (lt_min (by norm_num) (lt_min (half_pos (hρg0 l)) (half_pos (hρak0 l))))
      (mul_pos (by norm_num) (lt_min (lt_min (by have := (hProp l).2.1; rw [(hProp l).2.2.1]; positivity)
        (div_pos (hP0.hcz_pos l) (by linarith [hP0.hLαv_pos l]))) (div_pos (hδfar0 l) (by linarith [hP0.hLφ_pos l]))))
    hρ_le_quarter := fun l => (min_le_left _ _).trans (min_le_left _ _)
    hRcol_bd := fun l => by linarith [hρ_p0 l, hP0.hRcol_bd l]
    hcz_bd := fun l => by nlinarith [hρ_p0 l, hP0.hcz_bd l, hP0.hLαv_pos l]
    hδfar_bd := fun l => by nlinarith [hρ_p0 l, hP0.hδfar_bd l, hP0.hLφ_pos l]
    hcut_pos := fun l => half_pos (hαn0 l), hcut_lt_αcut := fun l => (half_lt_self (hαn0 l)).trans_le (hαn_le l)
    hαcut_le := hP0.hαcut_le, hrpole_pos := hP0.hrpole_pos, hRcol_eq := hP0.hRcol_eq,
    hrunell_pos := hP0.hrunell_pos, hrunell_lt := hP0.hrunell_lt, hδfar_pos := hδfar0,
    hδfar_le := hP0.hδfar_le, hcz_pos := hP0.hcz_pos, hLφ_pos := hP0.hLφ_pos, hLαv_pos := hP0.hLαv_pos }
  obtain ⟨oc, probe, ε, S1, sep, Z_res, G, Sel, R, CA, CB, b_clif, hGood⟩ :=
    swFinal_canonical08F2Good_exists hEx r_res hP.hr_pos hP.hr_le ρ_user hP.hρ_pos cut_extra hP.hcut_pos
  have hOff_lt (i : Bool × S2BPuncIdx Sel) : (R i.1).num.offset i.2 < α_cut (cdxAstra25_partnerBase Sel i.2) :=
    (hGood.h04A.hCut i).trans_lt (hP.hcut_lt_αcut _)
  let qv : SwFinal04Qv Qv.Q.S.κ :=
    (fun l => ((r_res l, ρ_user l, cut_extra l, α_cut l), (r_pole l, R_col l, r_unell l, δ_W l),
       (δ_far l, c_z l, L_φ l, L_αv l)),
     fun l => (x_l l, b_q l, b_w_base l), φ_cut, fun l => (δ₀ l, ρ_graph l), a_k)
  refine ⟨(qv, oc, probe, ε, S1, Z_res, b_clif), sep, G, Sel, R, (CA, CB), {
    hP := hP, hGood := hGood, hW_inj := fun l => (hProp l).2.2.2.2.2.2.2.2.2.2.1,
    hCornerOpen := fun l => (image_mono (closedBall_subset_closedBall (hδfar_corn l))).trans (hrcorn_sub l),
    hφ_bd := fun l => (hProp l).2.2.2.2.2.2.2.2.2.2.2.1, hφ_lip := fun l => (hProp l).2.2.2.2.2.2.2.2.2.2.2.2.1,
    hδ₀_pos := hδ₀0, hδfar_le_2δ₀ := hδfar_2δ₀, hρg_pos := hρg0, hρg_le := hρg_le,
    hρu_lt_ρg := fun l => by
      have : ρ_user l ≤ ρ_graph l / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith [hρg0 l],
    hx_band := fun l => by dsimp only [SwFinal04Qv.x_l, SwFinal04Qv.δ₀, qv]; rw [hx_eq l]; exact hx₀_band l,
    hx_punc := fun l j => by dsimp only [SwFinal04Qv.x_l, SwFinal04Qv.δ₀, qv]; rw [hx_eq l]; exact hx₀_punc l j,
    hak_cd := hak_cd, hak_0 := fun l => by dsimp only [SwFinal04Qv.a_k, SwFinal04Qv.x_l, qv]; rw [hx_eq l]; exact hak_0 l,
    hak_small := fun l v hv => hρak_bd l v (by
      have : ρ_user l ≤ ρ_ak l / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith [hρak0 l]),
    hGraph := hGraph,
    hz_near := fun i => hαn_spec (cdxAstra25_partnerBase Sel i.2) ((R i.1).num.offset i.2)
      ((R i.1).num.offset_pos i.2) ((hGood.h04A.hCut i).trans_lt (half_lt_self (hαn0 _)))
      ((R i.1).num.offset_bd i.2) ((R i.1).num.width_pos i.2) ((R i.1).num.width_bd i.2)
      ((R i.1).torus i.2) (swFinal03_z_p R i) (swFinal03_z_p_props R i).2.2.2.1,
    hcz_sep := fun i j hl => by
      have haux : ∀ {l₁ l₂} (heq : l₁ = l₂) {α₁ α₂} (_ : 0 < α₁) (_ : α₁ < α_cut l₁)
          (_ : 0 < α₂) (_ : α₂ < α_cut l₂) (h1 : |α₁| ≤ 1 / 16) (h2 : |α₂| ≤ 1 / 16)
          {w₁ w₂} (hw10 : 0 < w₁) (hw132 : w₁ ≤ 1 / 32) (hw20 : 0 < w₂) (hw232 : w₂ ≤ 1 / 32)
          (T₁ : SwarmV5.SwarmLiftedParallelTorus Qv l₁ false α₁ w₁ h1 hw10 hw132)
          (T₂ : SwarmV5.SwarmLiftedParallelTorus Qv l₂ false α₂ w₂ h2 hw20 hw232) (z₁ z₂ : ClosedD2),
          (Qv.Q.S.whitney l₁).core z₁ = T₁.torusMap (torusChordMap 0) →
          (Qv.Q.S.whitney l₂).core z₂ = T₂.torusMap (torusChordMap 0) → c_z l₁ * |α₁ - α₂| ≤ ‖z₁.1 - z₂.1‖ := by
        intro l₁ l₂ heq α₁ α₂; subst heq; exact (hProp l₁).2.2.2.2.2.2.2.2.2.2.2.2.2.2 α₁ α₂
      exact haux hl ((R i.1).num.offset_pos i.2) (hOff_lt i) ((R j.1).num.offset_pos j.2) (hOff_lt j)
        ((R i.1).num.offset_bd i.2) ((R j.1).num.offset_bd j.2) ((R i.1).num.width_pos i.2)
        ((R i.1).num.width_bd i.2) ((R j.1).num.width_pos j.2) ((R j.1).num.width_bd j.2)
        ((R i.1).torus i.2) ((R j.1).torus j.2) (swFinal03_z_p R i) (swFinal03_z_p R j)
        (swFinal03_z_p_props R i).2.2.2.1 (swFinal03_z_p_props R j).2.2.2.1,
    hMidJ_build := fun l α w_don hα0 hαlt hw0 hwα hα16 hw32 T_don z_α hhit flipW b_pole
        R_in R_sync R_mid d_thin hRin0 hRis hRsm hRmc hRmid_far hd0 hd1 => by
      obtain ⟨ρ_max, hρmax0, hOut⟩ := hBuild₀ l hα0 hαlt hw0 hwα hα16 hw32 T_don z_α hhit
        flipW b_pole hRin0 hRis hRsm hRmc (hRmid_far.trans_le (by linarith [hδfar_le0 l])) hd0 hd1
      refine ⟨ρ_max, hρmax0, fun hρw0 hρwle => ?_⟩
      obtain ⟨A_out, h1, h2, h3, h4, h5⟩ := hOut hρw0 hρwle
      refine ⟨A_out, h1, h2, fun y hy => ?_, fun z hz hv => h4 z (ball_subset_ball (hδfar_le0 l) hz) hv, h5⟩
      rcases h3 y hy with ⟨u, v, _, hR1, hR2, hsh, rfl⟩ | hThin | hRes
      · exact Or.inl ⟨u, v, hR1, hR2, hsh, rfl⟩
      · exact Or.inr (Or.inl hThin)
      · dsimp only [SwFinal04Qv.r_res, qv]; rw [(hr0_spec l).2.2] at hRes; exact Or.inr (Or.inr hRes) }⟩

variable (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)

/-- Single frozen non-dependent `Qv` + Stage-1 tuple (`Classical.choose`). -/
def swFinal04_g1 : Sw04G1 η_fill Qv hLift := Classical.choose (swFinal04_exists hEx)
def swFinal04_qv : SwFinal04Qv Qv.Q.S.κ := (swFinal04_g1 hEx).1
def swFinal04_oc : Sub24OutwardCaps Qv hLift := (swFinal04_g1 hEx).2.1
def swFinal04_probe : Sub24ForeignBaseProbe Qv hLift := (swFinal04_g1 hEx).2.2.1
def swFinal04_ε : SwarmV5.SwarmV4CapLabel Qv → ℝ := (swFinal04_g1 hEx).2.2.2.1
def swFinal04_S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift := (swFinal04_g1 hEx).2.2.2.2.1
def swFinal04_Z_res : Set M := (swFinal04_g1 hEx).2.2.2.2.2.1
def swFinal04_b_clif : Qv.Q.S.κ → ℝ := (swFinal04_g1 hEx).2.2.2.2.2.2

private theorem sw04_t1 : Sw04Tail1 (swFinal04_qv hEx) (swFinal04_oc hEx) (swFinal04_probe hEx)
    (swFinal04_ε hEx) (swFinal04_S1 hEx) (swFinal04_Z_res hEx) (swFinal04_b_clif hEx) :=
  Classical.choose_spec (swFinal04_exists hEx)

def swFinal04_sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift (swFinal04_oc hEx) (swFinal04_S1 hEx) :=
  Classical.choose (sw04_t1 hEx)

private theorem sw04_t2 : Sw04Tail2 (swFinal04_qv hEx) (swFinal04_oc hEx) (swFinal04_probe hEx)
    (swFinal04_ε hEx) (swFinal04_S1 hEx) (swFinal04_sep hEx) (swFinal04_Z_res hEx) (swFinal04_b_clif hEx) :=
  Classical.choose_spec (sw04_t1 hEx)

def swFinal04_G : Extra05EGenericCapFamily (s2bParBdry (S1 := swFinal04_S1 hEx) (hG_eq := (swFinal04_sep hEx).hG_eq))
    (s2bInitCap (swFinal04_sep hEx)) P.orient (s2bZopen Qv (swFinal04_S1 hEx)) (s2bZcore (swFinal04_sep hEx)) :=
  Classical.choose (sw04_t2 hEx)

private theorem sw04_t3 : Sw04Tail3 (swFinal04_qv hEx) (swFinal04_oc hEx) (swFinal04_probe hEx)
    (swFinal04_ε hEx) (swFinal04_S1 hEx) (swFinal04_sep hEx) (swFinal04_Z_res hEx) (swFinal04_G hEx) (swFinal04_b_clif hEx) :=
  Classical.choose_spec (sw04_t2 hEx)

def swFinal04_Sel : Extra05EPunctureSelection (swFinal04_G hEx) := Classical.choose (sw04_t3 hEx)

private theorem sw04_t4 : Sw04Tail4 (swFinal04_qv hEx) (swFinal04_oc hEx) (swFinal04_probe hEx)
    (swFinal04_ε hEx) (swFinal04_S1 hEx) (swFinal04_sep hEx) (swFinal04_Z_res hEx) (swFinal04_G hEx)
    (swFinal04_Sel hEx) (swFinal04_b_clif hEx) :=
  Classical.choose_spec (sw04_t3 hEx)

def swFinal04_R : Bool → CdxAstraV3BDonorFamily (swFinal04_Sel hEx) := Classical.choose (sw04_t4 hEx)

private theorem sw04_t5 : Sw04Tail5 (swFinal04_qv hEx) (swFinal04_oc hEx) (swFinal04_probe hEx)
    (swFinal04_ε hEx) (swFinal04_S1 hEx) (swFinal04_sep hEx) (swFinal04_Z_res hEx) (swFinal04_G hEx)
    (swFinal04_Sel hEx) (swFinal04_R hEx) (swFinal04_b_clif hEx) :=
  Classical.choose_spec (sw04_t4 hEx)

private def sw04_cab := Classical.choose (sw04_t5 hEx)
def swFinal04_CA := (sw04_cab hEx).1
def swFinal04_CB := (sw04_cab hEx).2

/-- All canonical backbone properties of the frozen `swFinal04_*` witnesses. -/
theorem swFinal04_props :
    SwFinal04Props (swFinal04_qv hEx) (swFinal04_oc hEx) (swFinal04_probe hEx) (swFinal04_ε hEx)
      (swFinal04_S1 hEx) (swFinal04_sep hEx) (swFinal04_Z_res hEx) (swFinal04_G hEx)
      (swFinal04_Sel hEx) (swFinal04_R hEx) (swFinal04_CA hEx) (swFinal04_CB hEx) (swFinal04_b_clif hEx) :=
  Classical.choose_spec (sw04_t5 hEx)

abbrev swFinal04_g := swFinalGroupF_g (swFinal04_Sel hEx)
abbrev swFinal04_slot := swFinalGroupF_slot (swFinal04_Sel hEx)
abbrev swFinal04_owner := swFinalGroupF_owner (swFinal04_Sel hEx)
abbrev swFinal04_N_br := swFinalRoom01_N_br (swFinal04_Sel hEx) (swFinal04_R hEx)
abbrev swFinal04_U_base_req := swFinalRoom01_U_base_req (swFinal04_sep hEx) (swFinal04_G hEx)
  (swFinal04_Sel hEx) (swFinal04_R hEx) (swFinal04_CA hEx) (swFinal04_CB hEx)
abbrev swFinal04_U_slot_req := swFinalRoom01_U_slot_req (swFinal04_sep hEx) (swFinal04_G hEx)
  (swFinal04_Sel hEx) (swFinal04_R hEx) (swFinal04_CA hEx) (swFinal04_CB hEx)
abbrev swFinal04_z_p := swFinal03_z_p (swFinal04_R hEx)

/-! ## Section 2: Catch #1 (`#521`) Global Graph-Straightening Shear `swFinal04_Φ_str` & `swFinal04_W_str` -/

/-- Global normal-preserving graph-straightening diffeomorphism `(u', v) ↦ (u' + (a_k l v - (x_l l).1), v)`. -/
def swFinal04_Φ_str (l : Qv.Q.S.κ) : SmoothEucDiffeo 4 :=
  let q := swFinal04_qv hEx; let Δ : Euc 2 → Euc 2 := fun v => q.a_k l v - (q.x_l l).1
  have hΔ : ContDiff ℝ ∞ Δ := ((swFinal04_props hEx).hak_cd l).sub contDiff_const
  { toEquiv := {
      toFun := fun z => euc2ProdToEuc4 (euc4FstCLM z + Δ (euc4SndCLM z), euc4SndCLM z)
      invFun := fun z => euc2ProdToEuc4 (euc4FstCLM z - Δ (euc4SndCLM z), euc4SndCLM z)
      left_inv := fun z => by
        dsimp only; change euc2ProdToEuc4 ((euc4FstCLM z + Δ (euc4SndCLM z)) - Δ (euc4SndCLM z), euc4SndCLM z) = z
        rw [add_sub_cancel_right]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
      right_inv := fun z => by
        dsimp only; change euc2ProdToEuc4 ((euc4FstCLM z - Δ (euc4SndCLM z)) + Δ (euc4SndCLM z), euc4SndCLM z) = z
        rw [sub_add_cancel]; exact euc2ProdToEuc4_euc4ToEuc2Prod z }
    contDiff_toFun := euc2ProdToEuc4CLM.contDiff.comp ((euc4FstCLM.contDiff.add (hΔ.comp euc4SndCLM.contDiff)).prodMk euc4SndCLM.contDiff)
    contDiff_invFun := euc2ProdToEuc4CLM.contDiff.comp ((euc4FstCLM.contDiff.sub (hΔ.comp euc4SndCLM.contDiff)).prodMk euc4SndCLM.contDiff) }

private lemma sw04_Φ_apply (l : Qv.Q.S.κ) (u v : Euc 2) :
    (swFinal04_Φ_str hEx l).toEquiv (euc2ProdToEuc4 (u, v)) =
      euc2ProdToEuc4 (u + ((swFinal04_qv hEx).a_k l v - ((swFinal04_qv hEx).x_l l).1), v) := by
  change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).1 +
    ((swFinal04_qv hEx).a_k l (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).2 - ((swFinal04_qv hEx).x_l l).1),
    (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).2) = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

/-- Straightened Whitney map `W_str l := (Qv.Q.S.whitney l).extMap ∘ (swFinal04_Φ_str hEx l).toEquiv`. -/
def swFinal04_W_str (l : Qv.Q.S.κ) : Euc4 → M :=
  (Qv.Q.S.whitney l).extMap ∘ (swFinal04_Φ_str hEx l).toEquiv

/-- Catch #1 (`#521`) properties of `swFinal04_Φ_str` / `swFinal04_W_str`. -/
theorem swFinal04_W_str_props (l : Qv.Q.S.κ) :
    let q := swFinal04_qv hEx
    (∀ z : Euc4, euc4SndCLM ((swFinal04_Φ_str hEx l).toEquiv z) = euc4SndCLM z) ∧
    (∀ u' : Euc 2, (swFinal04_Φ_str hEx l).toEquiv (euc2ProdToEuc4 (u', 0)) = euc2ProdToEuc4 (u', 0)) ∧
    (∀ u' v : Euc 2, ‖u' - (q.x_l l).1‖ ≤ q.δ_far l / 2 → ‖v‖ ≤ (3 / 2 : ℝ) * q.ρ_user l →
      (swFinal04_W_str hEx l (euc2ProdToEuc4 (u', v)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l ↔ u' = (q.x_l l).1)) := by
  intro q; have hPr := swFinal04_props hEx
  refine ⟨fun z => by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4],
    fun u' => by rw [sw04_Φ_apply, hPr.hak_0 l, sub_self, add_zero],
    fun u' v hu hv => ?_⟩
  have hΔ := hPr.hak_small l v hv
  have hu1 : ‖u' + (q.a_k l v - (q.x_l l).1)‖ ≤ 1 := by
    have h1 := norm_add_le (u' - (q.x_l l).1) (q.x_l l).1; rw [sub_add_cancel] at h1
    linarith [norm_add_le u' (q.a_k l v - (q.x_l l).1), (hPr.hx_band l).trans (Qv.Q.bandStart_lt_half l), hPr.hδfar_le_2δ₀ l, hPr.hδ₀_pos l]
  change (Qv.Q.S.whitney l).extMap ((swFinal04_Φ_str hEx l).toEquiv (euc2ProdToEuc4 (u', v))) ∈ _ ↔ _
  rw [sw04_Φ_apply, hPr.hGraph l _ v hu1 (hv.trans (hPr.hρu_lt_ρg l).le)]
  exact ⟨fun h => sub_eq_zero.mp (by rw [← add_sub_cancel_right u' (q.a_k l v - (q.x_l l).1), h]; abel), fun h => by rw [h]; abel⟩

/-! ## Section 3: Catch #2 (`#521`) Frozen `ε_post ∈ (0, 1/2)` & Post-`S1` Clearances -/

/-- Closed post-`S1` obstacle union excluding own `swarmRetainedBase l` and own `exactNeckAndSlab Qv l`. -/
def swFinal04_postS1Obs_exceptOwnBaseAndNeck (l : Qv.Q.S.κ) : Set M :=
  swFinalTopAll (swFinal04_CA hEx) (swFinal04_CB hEx) ∪ (⋃ x, range ((swFinal04_G hEx).C x).disc.core) ∪
    swFinalE1ThinDonorUnion (swFinal04_R hEx) ∪ (stage3WhitneyObstacle P Qv.Q.S.F' ∪ v6StepDKbB Qv) ∪
    s2bLocalFillGropeUnion (swFinal04_S1 hEx) ∪
    (((Qv.Q.S.outerCollar l).collarMap '' outerCollarClosedHalf) ∪
      ⋃ m : {m : Qv.Q.S.κ // m ≠ l}, range (Qv.Q.S.outerCollar m.1).collarMap) ∪
    ((⋃ m : Qv.Q.S.κ, range ((swFinal04_sep hEx).M_A1 m).disc.core) ∪
      (⋃ m : Qv.Q.S.κ, range ((swFinal04_sep hEx).M_B1 m).disc.core)) ∪
    extra05E_crescentUnion Qv ∪
    (⋃ m : {m : Qv.Q.S.κ // m ≠ l}, ((swFinal04_S1 hEx).T m.1).stage.toThickened.thickening) ∪
    (⋃ j : Fin ((swFinal04_S1 hEx).C l).g, ((swFinal04_S1 hEx).t l).torusMap j '' modelPuncturedTorus4D) ∪
    (⋃ m : {m : Qv.Q.S.κ // m ≠ l}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m.1)

private lemma sw04_obs_cl (l : Qv.Q.S.κ) : IsClosed (swFinal04_postS1Obs_exceptOwnBaseAndNeck hEx l) := by
  have hPr := swFinal04_props hEx
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let _ : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    (isClosed_le continuous_const (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))).isCompact
  have hCol : IsClosed (((Qv.Q.S.outerCollar l).collarMap '' outerCollarClosedHalf) ∪
      ⋃ m : {m : Qv.Q.S.κ // m ≠ l}, range (Qv.Q.S.outerCollar m.1).collarMap) :=
    (isCompact_outerCollarClosedHalf.image (Qv.Q.S.outerCollar l).isEmbedding.continuous).isClosed.union
      ((Qv.Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun m =>
        (isCompact_range (Qv.Q.S.outerCollar m.1).isEmbedding.continuous).isClosed)
  have hM1 : IsClosed ((⋃ m : Qv.Q.S.κ, range ((swFinal04_sep hEx).M_A1 m).disc.core) ∪
      (⋃ m : Qv.Q.S.κ, range ((swFinal04_sep hEx).M_B1 m).disc.core)) :=
    (((extra05E_sep_MA1_lf (swFinal04_sep hEx)).subset fun m => ((swFinal04_sep hEx).M_A1 m).disc.range_core_subset).isClosed_iUnion
      fun m => (isCompact_range ((swFinal04_sep hEx).M_A1 m).disc.core.continuous).isClosed).union
    (((extra05E_sep_MB1_lf (swFinal04_sep hEx)).subset fun m => ((swFinal04_sep hEx).M_B1 m).disc.range_core_subset).isClosed_iUnion
      fun m => (isCompact_range ((swFinal04_sep hEx).M_B1 m).disc.core.continuous).isClosed)
  have hFT : IsClosed (⋃ m : {m : Qv.Q.S.κ // m ≠ l}, ((swFinal04_S1 hEx).T m.1).stage.toThickened.thickening) :=
    ((extra05E_stage1_thickening_lf (swFinal04_S1 hEx)).comp_injective Subtype.val_injective).isClosed_iUnion
      fun m => ((swFinal04_S1 hEx).T m.1).stage.toThickened.isCompact_thickening.isClosed
  refine (((((((((((swV3BSub32_04B_topAll_isClosed_and_clear hPr.hGood.h04A).1.union
    (((swFinal04_G hEx).lf.subset fun x => ((swFinal04_G hEx).C x).disc.range_core_subset).isClosed_iUnion fun x =>
      (isCompact_range ((swFinal04_G hEx).C x).disc.core.continuous).isClosed)).union
    (swFinalE1_donorUnions_closed_and_clear hPr.hGood.h04A).2.1).union
    (Qv.Q.S.isClosed_obstacleW.union (bdyV2_v6StepDKbB_isClosed Qv))).union
    (s2bLocalFillGropeUnion_isClosed (swFinal04_S1 hEx))).union hCol).union hM1).union
    (extra05E_crescentUnion_isClosed Qv hLift hEx.toFull)).union hFT).union
    (isClosed_iUnion_of_finite fun j => (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((swFinal04_S1 hEx).t l).htor_cd j |>.continuousOn.mono (((swFinal04_S1 hEx).t l).htor_dom j))).isClosed)).union
    (((hEx.toFull.cornerChart_lf.subset (swM1Donor_neckSlab_sub_imgBall (Qv := Qv))).comp_injective
      Subtype.val_injective).isClosed_iUnion fun m => s2b_ownNeckSlab_isClosed Qv m.1))

private lemma sw04_retPt (l : Qv.Q.S.κ) {u v : Euc 2}
    (hu : ‖u - ((swFinal04_qv hEx).x_l l).1‖ ≤ (5 / 8 : ℝ) * (swFinal04_qv hEx).δ_far l)
    (hv : ‖v‖ ≤ ((swFinal04_S1 hEx).ρ l).1) :
    let S1 := swFinal04_S1 hEx
    ‖u‖ < Qv.Q.bandStart l ∧ ‖u‖ ≤ S1.B.a l ∧ (∀ j, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖) ∧
    ∃ p : StandardHandle, (p.1 : Euc 2) = u ∧ (∀ j, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖) ∧
      preparedThinMap (S1.ρ l).1 (S1.B.a l) (handleToEuc4 p) = euc2ProdToEuc4 (u, v) ∧
      (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) = (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, v)) := by
  intro S1; have hPr := swFinal04_props hEx; let q := swFinal04_qv hEx; have hρ0 := (S1.ρ l).2.1
  have hu_b : ‖u‖ < Qv.Q.bandStart l := by
    have h := norm_add_le (u - (q.x_l l).1) (q.x_l l).1; rw [sub_add_cancel] at h
    linarith [hPr.hx_band l, hPr.hδfar_le_2δ₀ l, hPr.hδ₀_pos l]
  have hu_a : ‖u‖ ≤ S1.B.a l := (hu_b.trans (S1.B.a_room l).1).le
  have hu_p : ∀ j, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖ := fun j => by
    have h := norm_add_le ((q.x_l l).1 - u) (u - (S1.C l).u j)
    rw [sub_add_sub_cancel, norm_sub_rev (q.x_l l).1 u] at h
    linarith [hPr.hx_punc l j, hPr.hδfar_le_2δ₀ l, hPr.hδ₀_pos l, ((S1.δ l).2 j).2]
  let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr ((hu_b.trans (Qv.Q.bandStart_lt_half l)).le.trans (by norm_num))⟩,
    ⟨((S1.ρ l).1)⁻¹ • v, mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le)]; exact (inv_mul_le_iff₀ hρ0).mpr (by linarith))⟩)
  refine ⟨hu_b, hu_a, hu_p, p, rfl, hu_p, ?_, ?_⟩
  · change preparedThinMap (S1.ρ l).1 (S1.B.a l) (euc2ProdToEuc4 (u, ((S1.ρ l).1)⁻¹ • v)) = _
    rw [preparedThinMap_product_eq_v3, thinNormalScale_eq_rho (by linarith [(S1.B.a_room l).2]) (by linarith), smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul]
  · change (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, ((S1.ρ l).1)⁻¹ • v)) = _
    rw [sub24_08E_baseF_eq_whitneyExt_linear S1 l hu_a, smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul]

private lemma sw04_ret_clear (l : Qv.Q.S.κ) {u v : Euc 2}
    (hu : ‖u - ((swFinal04_qv hEx).x_l l).1‖ ≤ (5 / 8 : ℝ) * (swFinal04_qv hEx).δ_far l)
    (hv : ‖v‖ ≤ ((swFinal04_S1 hEx).ρ l).1) :
    (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, v)) ∈ interior ((swFinal04_S1 hEx).B.N l) ∩ (Qv.Q.cornerChart l).chart.imgOpenBall ∧
    (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, v)) ∉ swFinal04_postS1Obs_exceptOwnBaseAndNeck hEx l := by
  have hPr := swFinal04_props hEx; let q := swFinal04_qv hEx; let S1 := swFinal04_S1 hEx; have hρ0 := (S1.ρ l).2.1
  have hClear0 := swFinalOutEnv_retCyl_at_rho_clear_all hPr.hGood l (q.x_l l) (r_u := (5 / 8 : ℝ) * q.δ_far l)
    (by linarith [hPr.hx_band l, (S1.B.a_room l).1, hPr.hδfar_le_2δ₀ l, hPr.hδ₀_pos l])
    (fun j => by linarith [hPr.hx_punc l j, ((S1.δ l).2 j).2, hPr.hδfar_le_2δ₀ l, hPr.hδ₀_pos l])
  have hK0 : (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, v)) ∈ swFinalOutEnv_retCyl Qv l (q.x_l l) ((5 / 8 : ℝ) * q.δ_far l) (S1.ρ l).1 :=
    ⟨euc2ProdToEuc4 (u, v), ⟨by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu, by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hv⟩, rfl⟩
  have hRet := hClear0.1 hK0
  have hS1 : (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, v)) ∈ (S1.T l).stage.toThickened.thickening := by rw [S1.stage1_thickening_eq]; exact Or.inl hRet
  have hCB : euc2ProdToEuc4 (u, v) ∈ closedBall (euc2ProdToEuc4 ((q.x_l l).1, 0)) (q.δ_far l) := by
    rw [mem_closedBall, dist_eq_norm, show euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 ((q.x_l l).1, 0) = euc2ProdToEuc4 (u - (q.x_l l).1, v) by ext k; fin_cases k <;> simp [euc2ProdToEuc4]]
    have : ‖v‖ ≤ q.δ_far l / 4 := by nlinarith [hPr.hGood.h04A.hρ l, hPr.hP.hδfar_bd l, hPr.hP.hLφ_pos l, hρ0]
    linarith [sw04_nprod (u - (q.x_l l).1) v, hPr.hP.hδfar_pos l]
  refine ⟨⟨S1.B.base_sub l (S1.ρ l) hRet, hPr.hCornerOpen l ⟨_, hCB, rfl⟩⟩, ?_⟩
  rintro ((((((((((hT | hC) | hTh) | hO) | hL) | hCo) | hM) | hCr) | hFT) | hOT) | hFN)
  · exact Set.disjoint_left.mp hClear0.2.2.2.2.1 hK0 hT
  · exact Set.disjoint_left.mp hClear0.2.2.1 hK0 hC
  · rcases mem_iUnion.mp hTh with ⟨j, hj⟩; exact Set.disjoint_left.mp (hPr.hGood.h04A.hDon j).2.2.2.2.2.1 hj (Or.inl (Or.inl (mem_iUnion.mpr ⟨l, hS1⟩)))
  · rcases hO with hW | hV
    · exact Set.disjoint_left.mp (S1.B.swarmRetainedBase_clear S1.ρ l) hRet hW
    · rcases mem_iUnion.mp hV with ⟨m, b, hb⟩
      exact Set.disjoint_left.mp (hPr.hGood.h04A.hClear.1.1.2.2.2.2.2 l m (extra05_capBIdx Qv m)) hRet
        ⟨b.1, ((Qv.capSmooth m (extra05_capBIdx Qv m)).disc.agrees_boundary b).trans hb⟩
  · dsimp only [s2bLocalFillGropeUnion] at hL
    rcases mem_iUnion.mp hL with ⟨⟨k₂, j₂⟩, hy₂⟩
    dsimp only at hy₂
    cases hk2 : (swFinal04_S1 hEx).kind k₂ j₂ with
    | parallelTorus => simp only [hk2] at hy₂; exact hy₂
    | localFill _ fill _ hdisj _ _ _ _ =>
      simp only [hk2] at hy₂; have hyLB := (union_subset fill.hGA_sub fill.hGB_sub) hy₂
      by_cases hkk : k₂ = l
      · subst hkk; exact Set.disjoint_left.mp hdisj hyLB hRet
      · have hf := (swFinal04_S1 hEx).localFill_disj_foreign_stage1 k₂ l hkk j₂
        rw [hk2] at hf; rw [S1.stage1_thickening_eq] at hS1; exact Set.disjoint_left.mp hf hyLB hS1
  · obtain ⟨hu_b, _, _, p, hp1, _, _, hF⟩ := sw04_retPt hEx l hu hv
    have hc := (S1.B.base l).collarOK (S1.ρ l).1 (S1.ρ l).2.1 (S1.ρ l).2.2
    rcases hCo with hCoOwn | hCoFor
    · exact hc.1 p (by rw [hp1]; exact (hu_b.trans (Qv.Q.bandStart_lt_half l)).trans (by norm_num))
        (by change (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∈ _; rw [hF]; exact hCoOwn)
    · rcases mem_iUnion.mp hCoFor with ⟨⟨m, hml⟩, hm⟩
      exact hc.2 m (Ne.symm hml) p (by change (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∈ _; rw [hF]; exact hm)
  · rcases hM with hMA | hMB
    · rcases mem_iUnion.mp hMA with ⟨m, hA⟩
      exact Set.disjoint_left.mp (swM1Donor_M1_clear_staticObs (swFinal04_sep hEx) m).1 hA (Or.inl (Or.inl (mem_iUnion.mpr ⟨l, hS1⟩)))
    · rcases mem_iUnion.mp hMB with ⟨m, hB⟩
      exact Set.disjoint_left.mp (swM1Donor_M1_clear_staticObs (swFinal04_sep hEx) m).2 hB (Or.inl (Or.inl (mem_iUnion.mpr ⟨l, hS1⟩)))
  · exact Set.disjoint_left.mp ((hPr.hGood.h04A.hClear.1.1.2.2.2.2.1 l).mono_right (subset_union_right.trans subset_union_left)) hRet hCr
  · rcases mem_iUnion.mp hFT with ⟨⟨m, hml⟩, hm⟩; exact Set.disjoint_left.mp (hClear0.2.2.2.2.2.1 m hml) hK0 hm
  · rcases mem_iUnion.mp hOT with ⟨j, hj⟩; exact Set.disjoint_left.mp (hClear0.2.1 l j) hK0 hj
  · rcases mem_iUnion.mp hFN with ⟨⟨m, hml⟩, hm⟩
    exact Set.disjoint_left.mp (extra05E_retBase_clear_foreignNeckSlab_of_probe (swFinal04_probe hEx) (fun k =>
      (hPr.hGood.h04A.hClear.1.1.2.2.2.2.1 k).mono_right ((subset_union_right.trans subset_union_left).trans subset_union_left)) m l hml) hRet hm

/-- Existence of post-`S1` height margin `ε_post l ∈ (0, 1/2)` clearing ALL post-`S1` obstacles
(plus own `swarmRetainedBase l` when `(S1.ρ l).1 < ‖v‖`) under BOTH `W.extMap` and `W_str l`. -/
theorem swFinal04_exists_eps_post (l : Qv.Q.S.κ) :
    let q := swFinal04_qv hEx; let S1 := swFinal04_S1 hEx
    ∃ ε_p : ℝ, 0 < ε_p ∧ ε_p < 1 / 2 ∧
      ∀ (u v : Euc 2), ‖u - (q.x_l l).1‖ ≤ q.δ_far l / 2 → ‖v‖ ≤ (1 + ε_p) * (S1.ρ l).1 →
        let z := euc2ProdToEuc4 (u, v)
        ((Qv.Q.S.whitney l).extMap z ∈ interior (S1.B.N l) ∩ (Qv.Q.cornerChart l).chart.imgOpenBall ∧
         (Qv.Q.S.whitney l).extMap z ∉ swFinal04_postS1Obs_exceptOwnBaseAndNeck hEx l ∧
         ((S1.ρ l).1 < ‖v‖ → (Qv.Q.S.whitney l).extMap z ∉ S1.B.swarmRetainedBase S1.ρ l)) ∧
        (swFinal04_W_str hEx l z ∈ interior (S1.B.N l) ∩ (Qv.Q.cornerChart l).chart.imgOpenBall ∧
         swFinal04_W_str hEx l z ∉ swFinal04_postS1Obs_exceptOwnBaseAndNeck hEx l ∧
         ((S1.ρ l).1 < ‖v‖ → swFinal04_W_str hEx l z ∉ S1.B.swarmRetainedBase S1.ρ l)) := by
  intro q S1; have hPr := swFinal04_props hEx; let W := Qv.Q.S.whitney l
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let z₀ : Euc4 := euc2ProdToEuc4 ((q.x_l l).1, 0); have hρ0 := (S1.ρ l).2.1
  have hP_c : Continuous (fun p : StandardHandle => preparedThinMap (S1.ρ l).1 (S1.B.a l) (handleToEuc4 p)) := by
    have ht : Continuous (preparedThinMap (S1.ρ l).1 (S1.B.a l)) := by
      unfold preparedThinMap
      exact (contDiff_affDisc4DInv 0 2).continuous.comp ((contDiff_thinNormalMap4D (by linarith [(S1.B.a_room l).1, Qv.Q.bandStart_pos l])
        (by linarith [(S1.B.a_room l).2])).continuous.comp (contDiff_affDisc4D 0 2).continuous)
    exact ht.comp (contDiff_euc2ProdToEuc4.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
  let S_far : Set StandardHandle := {p | (∀ j, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖) ∧
      preparedThinMap (S1.ρ l).1 (S1.B.a l) (handleToEuc4 p) ∉ ball z₀ (q.δ_W l)}
  have hSf_cl : IsClosed S_far := by
    rw [show S_far = (⋂ j, {p : StandardHandle | (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖}) ∩
      (fun p => preparedThinMap (S1.ρ l).1 (S1.B.a l) (handleToEuc4 p)) ⁻¹' (ball z₀ (q.δ_W l))ᶜ by ext p; simp [S_far]]
    exact (isClosed_iInter fun j => isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)).inter
      (isOpen_ball.isClosed_compl.preimage hP_c)
  let K_far : Set M := (fun p : StandardHandle => (S1.B.base l).F (S1.ρ l) (handleToEuc4 p)) '' S_far
  have hKf_cl : IsClosed K_far := (hSf_cl.isCompact.image (W.contMDiff_extMap.continuous.comp hP_c)).isClosed
  let U_g : Set M := (interior (S1.B.N l) ∩ (Qv.Q.cornerChart l).chart.imgOpenBall) ∩
    (swFinal04_postS1Obs_exceptOwnBaseAndNeck hEx l)ᶜ ∩ K_farᶜ
  have hUg : IsOpen U_g := ((isOpen_interior.inter (Qv.Q.cornerChart l).chart.isOpen_imgOpenBall).inter
    (sw04_obs_cl hEx l).isOpen_compl).inter hKf_cl.isOpen_compl
  have hNotFar : ∀ u v : Euc 2, ‖u - (q.x_l l).1‖ ≤ (5 / 8 : ℝ) * q.δ_far l → ‖v‖ ≤ (S1.ρ l).1 →
      W.extMap (euc2ProdToEuc4 (u, v)) ∉ K_far := by
    intro u v hu hv ⟨p, ⟨hpr, hpo⟩, hpe⟩
    obtain ⟨_, _, _, p₀, _, hp₀p, hp₀th, hF0⟩ := sw04_retPt hEx l hu hv
    have hp0 := ((S1.B.base l).chartOK (S1.ρ l)).2.2.2.2.1 ⟨p, hpr, rfl⟩ ⟨p₀, hp₀p, rfl⟩ (hpe.trans hF0.symm)
    apply hpo; rw [hp0, hp₀th, mem_ball, dist_eq_norm, show euc2ProdToEuc4 (u, v) - z₀ = euc2ProdToEuc4 (u - (q.x_l l).1, v) by
      ext k; fin_cases k <;> simp [z₀, euc2ProdToEuc4]]
    have : ‖v‖ < q.δ_far l / 4 := by nlinarith [hPr.hGood.h04A.hρ l, hPr.hP.hδfar_bd l, hPr.hP.hLφ_pos l, hρ0]
    linarith [sw04_nprod (u - (q.x_l l).1) v, hPr.hP.hδfar_le l, hPr.hP.hδfar_pos l]
  obtain ⟨ε₁, hε10, hε1h, h1⟩ := swFinalOutEnv_compact_radial_thicken W.contMDiff_extMap.continuous
    (q.x_l l).1 (r_u := q.δ_far l / 2) hρ0 hUg (by
      rintro _ ⟨z, ⟨hu, hv⟩, rfl⟩
      rw [show z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) by rw [Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]]
      exact ⟨sw04_ret_clear hEx l (by linarith [hPr.hP.hδfar_pos l]) hv, hNotFar _ _ (by linarith [hPr.hP.hδfar_pos l]) hv⟩)
  obtain ⟨ε₂, hε20, hε2h, h2⟩ := swFinalOutEnv_compact_radial_thicken
    (W.contMDiff_extMap.continuous.comp (swFinal04_Φ_str hEx l).contDiff_toFun.continuous)
    (q.x_l l).1 (r_u := q.δ_far l / 2) hρ0 hUg (by
      rintro _ ⟨z, ⟨hu, hv⟩, rfl⟩
      have hΔ := hPr.hak_small l (euc4ToEuc2Prod z).2 (hv.trans (by linarith [hPr.hGood.h04A.hρ l, hρ0]))
      have hsh : ‖((euc4ToEuc2Prod z).1 + (q.a_k l (euc4ToEuc2Prod z).2 - (q.x_l l).1)) - (q.x_l l).1‖ ≤ (5 / 8 : ℝ) * q.δ_far l := by
        rw [show ((euc4ToEuc2Prod z).1 + (q.a_k l (euc4ToEuc2Prod z).2 - (q.x_l l).1)) - (q.x_l l).1 =
          ((euc4ToEuc2Prod z).1 - (q.x_l l).1) + (q.a_k l (euc4ToEuc2Prod z).2 - (q.x_l l).1) by abel]
        linarith [norm_add_le ((euc4ToEuc2Prod z).1 - (q.x_l l).1) (q.a_k l (euc4ToEuc2Prod z).2 - (q.x_l l).1)]
      dsimp only [Function.comp_apply, swFinal04_Φ_str, euc4FstCLM, euc4SndCLM]
      exact ⟨sw04_ret_clear hEx l hsh hv, hNotFar _ _ hsh hv⟩)
  let ε_p : ℝ := min ε₁ ε₂; have hε0 : 0 < ε_p := lt_min hε10 hε20; have hεh : ε_p < 1 / 2 := (min_le_left _ _).trans_lt hε1h
  have hNoRet : ∀ (u' v : Euc 2), ‖u' - (q.x_l l).1‖ ≤ (5 / 8 : ℝ) * q.δ_far l →
      (S1.ρ l).1 < ‖v‖ → ‖v‖ ≤ (1 + ε_p) * (S1.ρ l).1 → W.extMap (euc2ProdToEuc4 (u', v)) ∉ K_far →
      W.extMap (euc2ProdToEuc4 (u', v)) ∉ S1.B.swarmRetainedBase S1.ρ l := by
    intro u' v hu' hv_gt hv_le hnf ⟨_, ⟨p, hpr, rfl⟩, hpe⟩
    have hpt : euc2ProdToEuc4 (u', v) ∈ ball z₀ (q.δ_W l) := by
      rw [mem_ball, dist_eq_norm, show euc2ProdToEuc4 (u', v) - z₀ = euc2ProdToEuc4 (u' - (q.x_l l).1, v) by ext k; fin_cases k <;> simp [z₀, euc2ProdToEuc4]]
      have : ‖v‖ < q.δ_far l / 4 := by nlinarith [hPr.hGood.h04A.hρ l, hPr.hP.hδfar_bd l, hPr.hP.hLφ_pos l, hεh, hρ0]
      linarith [sw04_nprod (u' - (q.x_l l).1) v, hPr.hP.hδfar_le l, hPr.hP.hδfar_pos l]
    have hzeq := hPr.hW_inj l (by by_contra ho; exact hnf ⟨p, ⟨hpr, ho⟩, hpe⟩) hpt hpe
    have hp1 : (p.1 : Euc 2) = u' := by
      have h := congrArg euc4FstCLM hzeq; change euc4FstCLM (preparedThinMap (S1.ρ l).1 (S1.B.a l) (euc2ProdToEuc4 (p.1.1, p.2.1))) = _ at h
      rw [preparedThinMap_product_eq_v3] at h; simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    have hu'_a : ‖u'‖ ≤ S1.B.a l := by
      have ht := norm_add_le (u' - (q.x_l l).1) (q.x_l l).1; rw [sub_add_cancel] at ht
      exact ((by linarith [hPr.hx_band l, hPr.hδfar_le_2δ₀ l, hPr.hδ₀_pos l] : ‖u'‖ < Qv.Q.bandStart l).trans (S1.B.a_room l).1).le
    have hvs : (S1.ρ l).1 • (p.2 : Euc 2) = v := by
      have h := congrArg euc4SndCLM hzeq; change euc4SndCLM (preparedThinMap (S1.ρ l).1 (S1.B.a l) (euc2ProdToEuc4 (p.1.1, p.2.1))) = _ at h
      rw [preparedThinMap_product_eq_v3, thinNormalScale_eq_rho (by linarith [(S1.B.a_room l).2]) (by rw [hp1]; linarith)] at h
      simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    have : ‖v‖ ≤ (S1.ρ l).1 := by rw [← hvs, norm_smul, Real.norm_of_nonneg hρ0.le]; exact mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp p.2.2)
    linarith
  refine ⟨ε_p, hε0, hεh, fun u v hu hv => ?_⟩
  have ⟨⟨hWi, hWo⟩, hWnf⟩ := h1 ⟨euc2ProdToEuc4 (u, v), ⟨by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu,
    by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hv.trans (mul_le_mul_of_nonneg_right (by linarith [min_le_left ε₁ ε₂]) hρ0.le)⟩, rfl⟩
  have ⟨⟨hSi, hSo⟩, hSnf⟩ := h2 ⟨euc2ProdToEuc4 (u, v), ⟨by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu,
    by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hv.trans (mul_le_mul_of_nonneg_right (by linarith [min_le_right ε₁ ε₂]) hρ0.le)⟩, rfl⟩
  have hΔ := hPr.hak_small l v (hv.trans (by nlinarith [hPr.hGood.h04A.hρ l, hεh, hρ0]))
  have hush : ‖(u + (q.a_k l v - (q.x_l l).1)) - (q.x_l l).1‖ ≤ (5 / 8 : ℝ) * q.δ_far l := by
    rw [show (u + (q.a_k l v - (q.x_l l).1)) - (q.x_l l).1 = (u - (q.x_l l).1) + (q.a_k l v - (q.x_l l).1) by abel]
    linarith [norm_add_le (u - (q.x_l l).1) (q.a_k l v - (q.x_l l).1)]
  refine ⟨⟨hWi, hWo, fun hgt => hNoRet u v (by linarith [hPr.hP.hδfar_pos l]) hgt hv hWnf⟩, ⟨hSi, hSo, fun hgt => ?_⟩⟩
  change W.extMap ((swFinal04_Φ_str hEx l).toEquiv (euc2ProdToEuc4 (u, v))) ∉ _ at hSnf ⊢
  rw [sw04_Φ_apply] at hSnf ⊢
  exact hNoRet _ v hush hgt hv hSnf

def swFinal04_ε_post (l : Qv.Q.S.κ) : ℝ := Classical.choose (swFinal04_exists_eps_post hEx l)
def swFinal04_R_hi_cap (l : Qv.Q.S.κ) : ℝ := 1 + swFinal04_ε_post hEx l / 4
def swFinal04_R_sync (l : Qv.Q.S.κ) : ℝ := (1 + swFinal04_ε_post hEx l / 2) * ((swFinal04_S1 hEx).ρ l).1
def swFinal04_R_mid (l : Qv.Q.S.κ) : ℝ := (1 + swFinal04_ε_post hEx l) * ((swFinal04_S1 hEx).ρ l).1

/-- All Catch #2 properties of `swFinal04_ε_post`, `swFinal04_R_hi_cap`, `swFinal04_R_sync`, `swFinal04_R_mid`. -/
theorem swFinal04_eps_post_props (l : Qv.Q.S.κ) :
    let q := swFinal04_qv hEx; let S1 := swFinal04_S1 hEx; let ε_p := swFinal04_ε_post hEx l
    0 < ε_p ∧ ε_p < 1 / 2 ∧ 1 < swFinal04_R_hi_cap hEx l ∧ swFinal04_R_hi_cap hEx l < 9 / 8 ∧
    swFinal04_R_hi_cap hEx l * (S1.ρ l).1 < swFinal04_R_sync hEx l ∧
    swFinal04_R_sync hEx l < swFinal04_R_mid hEx l ∧
    swFinal04_R_mid hEx l < q.R_col l ∧ swFinal04_R_mid hEx l ≤ 1 ∧
    q.L_αv l * swFinal04_R_mid hEx l < q.c_z l / 4 ∧
    (1 + q.L_φ l) * swFinal04_R_mid hEx l < q.δ_far l / 4 ∧
    (∀ (u v : Euc 2), ‖u - (q.x_l l).1‖ ≤ q.δ_far l / 2 → ‖v‖ ≤ swFinal04_R_mid hEx l →
      let z := euc2ProdToEuc4 (u, v)
      ((Qv.Q.S.whitney l).extMap z ∈ interior (S1.B.N l) ∩ (Qv.Q.cornerChart l).chart.imgOpenBall ∧
       (Qv.Q.S.whitney l).extMap z ∉ swFinal04_postS1Obs_exceptOwnBaseAndNeck hEx l ∧
       ((S1.ρ l).1 < ‖v‖ → (Qv.Q.S.whitney l).extMap z ∉ S1.B.swarmRetainedBase S1.ρ l)) ∧
      (swFinal04_W_str hEx l z ∈ interior (S1.B.N l) ∩ (Qv.Q.cornerChart l).chart.imgOpenBall ∧
       swFinal04_W_str hEx l z ∉ swFinal04_postS1Obs_exceptOwnBaseAndNeck hEx l ∧
       ((S1.ρ l).1 < ‖v‖ → swFinal04_W_str hEx l z ∉ S1.B.swarmRetainedBase S1.ρ l))) := by
  intro q S1 ε_p; have hPr := swFinal04_props hEx
  obtain ⟨h0, hh, hCyl⟩ := Classical.choose_spec (swFinal04_exists_eps_post hEx l)
  have h0' : 0 < ε_p := h0; have hh' : ε_p < 1 / 2 := hh
  have hρ0 := (S1.ρ l).2.1; have hρle := hPr.hGood.h04A.hρ l
  have hRm : swFinal04_R_mid hEx l < (3 / 2 : ℝ) * q.ρ_user l := by
    change (1 + ε_p) * (S1.ρ l).1 < _; nlinarith
  exact ⟨h0', hh', by change 1 < 1 + ε_p / 4; linarith, by change 1 + ε_p / 4 < 9 / 8; linarith,
    by change (1 + ε_p / 4) * (S1.ρ l).1 < (1 + ε_p / 2) * (S1.ρ l).1; nlinarith,
    by change (1 + ε_p / 2) * (S1.ρ l).1 < (1 + ε_p) * (S1.ρ l).1; nlinarith,
    hRm.trans (hPr.hP.hRcol_bd l), by linarith [hPr.hP.hρ_le_quarter l],
    by nlinarith [hPr.hP.hcz_bd l, hPr.hP.hLαv_pos l], by nlinarith [hPr.hP.hδfar_bd l, hPr.hP.hLφ_pos l], hCyl⟩

/-! ## Section 4: `#520` Frozen Static Cylinder `K_cyl_full` & Sheared Lower Envelope `K_low_static` -/

private lemma sw04_ex_rcap :
    let q := swFinal04_qv hEx; let Sel := swFinal04_Sel hEx; let R := swFinal04_R hEx
    ∃ ρ_cap : Bool × S2BPuncIdx Sel → ℝ,
      (∀ i, 0 < ρ_cap i ∧ ρ_cap i ≤ q.δ_far (cdxAstra25_partnerBase Sel i.2) / 16 ∧
        ‖(swFinal04_z_p hEx i).1‖ + ρ_cap i ≤ (swFinal04_S1 hEx).B.a (cdxAstra25_partnerBase Sel i.2)) ∧
      (∀ i j, i ≠ j → cdxAstra25_partnerBase Sel i.2 = cdxAstra25_partnerBase Sel j.2 →
        2 * ρ_cap i + 2 * ρ_cap j < (q.c_z (cdxAstra25_partnerBase Sel i.2) / 2) *
          |(R i.1).num.offset i.2 - (R j.1).num.offset j.2|) := by
  intro q Sel R; have hPr := swFinal04_props hEx
  obtain ⟨gap_α, _, ρ_band, _, _, _, _, _, hgapα, _, hρb, _, _, _⟩ :=
    swFinal03_exists_sameBase_gaps_and_poleRooms hEx.toFull hPr.hGood
  let ρ_cap : Bool × S2BPuncIdx Sel → ℝ := fun i =>
    min (ρ_band i) (min (q.δ_far (cdxAstra25_partnerBase Sel i.2) / 16)
      ((q.c_z (cdxAstra25_partnerBase Sel i.2) / 16) * gap_α i))
  refine ⟨ρ_cap, fun i => ⟨lt_min (hρb i).1 (lt_min (div_pos (hPr.hP.hδfar_pos _) (by norm_num))
      (mul_pos (div_pos (hPr.hP.hcz_pos _) (by norm_num)) (hgapα i).1)),
    (min_le_right _ _).trans (min_le_left _ _),
    by have : ρ_cap i ≤ ρ_band i := min_le_left _ _; linarith [(hρb i).2]⟩, fun i j hij hl => ?_⟩
  have h1 : ρ_cap i ≤ (q.c_z (cdxAstra25_partnerBase Sel i.2) / 16) * gap_α i := (min_le_right _ _).trans (min_le_right _ _)
  have h2 : ρ_cap j ≤ (q.c_z (cdxAstra25_partnerBase Sel j.2) / 16) * gap_α j := (min_le_right _ _).trans (min_le_right _ _)
  rw [← hl] at h2
  have hgi := (hgapα i).2 j hij hl; have hgj : gap_α j ≤ |(R i.1).num.offset i.2 - (R j.1).num.offset j.2| := by
    rw [abs_sub_comm]; exact (hgapα j).2 i hij.symm hl.symm
  have hαp : 0 < |(R i.1).num.offset i.2 - (R j.1).num.offset j.2| :=
    abs_pos.mpr (sub_ne_zero.mpr (swFinal03_sameBase_offset_and_pole_ne hPr.hGood hij hl).2.2)
  have hcz := hPr.hP.hcz_pos (cdxAstra25_partnerBase Sel i.2); nlinarith

def swFinal04_ρ_cap : Bool × S2BPuncIdx (swFinal04_Sel hEx) → ℝ := Classical.choose (sw04_ex_rcap hEx)

def swFinal04_K_cyl_full (l : Qv.Q.S.κ) : Set M :=
  swFinalOutEnv_retCyl Qv l ((swFinal04_qv hEx).x_l l) ((swFinal04_qv hEx).δ_far l / 2) (swFinal04_R_mid hEx l)

def swFinal04_K_low_static (i : Bool × S2BPuncIdx (swFinal04_Sel hEx)) : Set M :=
  let q := swFinal04_qv hEx; let l := cdxAstra25_partnerBase (swFinal04_Sel hEx) i.2
  (Qv.Q.S.whitney l).extMap '' {z : Euc4 | ((swFinal04_S1 hEx).ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ ∧
    ‖(euc4ToEuc2Prod z).2‖ ≤ swFinal04_R_mid hEx l ∧
    ‖(euc4ToEuc2Prod z).1 - ((swFinal04_z_p hEx i).1 +
      swP1MidJ_02D1_shearBump (swFinal04_R_sync hEx l) (swFinal04_R_mid hEx l) ‖(euc4ToEuc2Prod z).2‖ •
        q.φ_cut l (((swFinal04_R hEx) i.1).num.offset i.2) (euc4ToEuc2Prod z).2)‖ ≤ 2 * swFinal04_ρ_cap hEx i}

/-- Full `#520` + `#521` static envelope properties for `swFinal04_ρ_cap`, `swFinal04_K_cyl_full`, `swFinal04_K_low_static`. -/
theorem swFinal04_K_low_static_and_shell_props :
    let q := swFinal04_qv hEx; let S1 := swFinal04_S1 hEx; let Sel := swFinal04_Sel hEx; let R := swFinal04_R hEx
    (∀ i, 0 < swFinal04_ρ_cap hEx i ∧ swFinal04_ρ_cap hEx i ≤ q.δ_far (cdxAstra25_partnerBase Sel i.2) / 16 ∧
      ‖(swFinal04_z_p hEx i).1‖ + swFinal04_ρ_cap hEx i ≤ S1.B.a (cdxAstra25_partnerBase Sel i.2)) ∧
    (∀ l : Qv.Q.S.κ, IsCompact (swFinal04_K_cyl_full hEx l) ∧ IsClosed (swFinal04_K_cyl_full hEx l) ∧
      swFinal04_K_cyl_full hEx l ⊆ interior (S1.B.N l) ∩ (Qv.Q.cornerChart l).chart.imgOpenBall ∧
      Disjoint (swFinal04_K_cyl_full hEx l) (swFinal04_postS1Obs_exceptOwnBaseAndNeck hEx l) ∧
      ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 (swFinal04_sep hEx).hG_eq,
        Disjoint (swFinal04_K_cyl_full hEx l) (range (extra05E_sub25_parBdry y).map)) ∧
    LocallyFinite (swFinal04_K_cyl_full hEx) ∧
    (∀ i : Bool × S2BPuncIdx Sel, let l := cdxAstra25_partnerBase Sel i.2
      swFinal04_K_low_static hEx i ⊆ swFinal04_K_cyl_full hEx l ∧
      swFinal04_K_low_static hEx i ⊆ swFinal04_N_br hEx (swFinal04_owner hEx i) ∧
      Disjoint (swFinal04_K_low_static hEx i) (swFinal04_postS1Obs_exceptOwnBaseAndNeck hEx l) ∧
      ∀ m : Qv.Q.S.κ, Disjoint (swFinal04_K_low_static hEx i) (S1.T m).stage.toThickened.thickening) ∧
    Pairwise (Disjoint on swFinal04_K_low_static hEx) ∧
    LocallyFinite (swFinal04_K_low_static hEx) ∧
    (∀ (i : Bool × S2BPuncIdx Sel) {R_in ρ_w : ℝ} {u v : Euc 2}, let l := cdxAstra25_partnerBase Sel i.2
      (S1.ρ l).1 < R_in → ρ_w ≤ swFinal04_ρ_cap hEx i → R_in ≤ ‖v‖ → ‖v‖ ≤ swFinal04_R_mid hEx l →
      ‖u - swP1MidJ_02D1_shearBump (swFinal04_R_sync hEx l) (swFinal04_R_mid hEx l) ‖v‖ •
        q.φ_cut l ((R i.1).num.offset i.2) v‖ ≤ 2 * ρ_w →
      (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 ((swFinal04_z_p hEx i).1 + u, v)) ∈ swFinal04_K_low_static hEx i) := by
  intro q S1 Sel R; have hPr := swFinal04_props hEx
  obtain ⟨hρpt, hρsep⟩ := Classical.choose_spec (sw04_ex_rcap hEx)
  have hCyl (l : Qv.Q.S.κ) : IsCompact (swFinal04_K_cyl_full hEx l) ∧ IsClosed (swFinal04_K_cyl_full hEx l) ∧
      swFinal04_K_cyl_full hEx l ⊆ interior (S1.B.N l) ∩ (Qv.Q.cornerChart l).chart.imgOpenBall ∧
      Disjoint (swFinal04_K_cyl_full hEx l) (swFinal04_postS1Obs_exceptOwnBaseAndNeck hEx l) ∧
      ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 (swFinal04_sep hEx).hG_eq,
        Disjoint (swFinal04_K_cyl_full hEx l) (range (extra05E_sub25_parBdry y).map) := by
    have hE := swFinal04_eps_post_props hEx l
    have hC := swFinalOutEnv_retCyl_isCompact Qv l (q.x_l l) (q.δ_far l / 2) (swFinal04_R_mid hEx l)
    have hS : swFinal04_K_cyl_full hEx l ⊆ interior (S1.B.N l) ∩ (Qv.Q.cornerChart l).chart.imgOpenBall := by
      rintro _ ⟨z, ⟨hu, hv⟩, rfl⟩
      rw [show z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) by rw [Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]]
      exact (hE.2.2.2.2.2.2.2.2.2.2 _ _ hu hv).1.1
    have hO : Disjoint (swFinal04_K_cyl_full hEx l) (swFinal04_postS1Obs_exceptOwnBaseAndNeck hEx l) := by
      rw [Set.disjoint_left]; rintro _ ⟨z, ⟨hu, hv⟩, rfl⟩ hm
      rw [show z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) by rw [Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]] at hm
      exact (hE.2.2.2.2.2.2.2.2.2.2 _ _ hu hv).1.2.1 hm
    refine ⟨hC, hC.isClosed, hS, hO, fun y => ?_⟩
    rw [Set.disjoint_left]; rintro pt hpt ⟨b, rfl⟩
    rcases y with ⟨ky, y2⟩; obtain ⟨hG, -, hBA, hBB⟩ := S1.stage1_basis_props ky
    have hT : ∃ j_c : Fin (S1.C ky).g, (extra05E_sub25_parBdry ⟨ky, y2⟩).map b ∈ (S1.t ky).torusMap j_c '' modelPuncturedTorus4D := by
      rcases y2 with ⟨j | j, _⟩
      · refine ⟨j.cast hG, torusBasisAMap b, (torusBasis_mem_and_not_bdry.1 b).1, ?_⟩
        have h := hBA (j.cast hG) b; rw [show (j.cast hG).cast hG.symm = j from Fin.ext rfl] at h; exact h.symm
      · refine ⟨j.cast hG, torusBasisBMap b, (torusBasis_mem_and_not_bdry.2 b).1, ?_⟩
        have h := hBB (j.cast hG) b; rw [show (j.cast hG).cast hG.symm = j from Fin.ext rfl] at h; exact h.symm
    obtain ⟨j_c, hj⟩ := hT
    by_cases hyl : ky = l
    · subst hyl; exact Set.disjoint_left.mp hO hpt (Or.inl (Or.inr (mem_iUnion.mpr ⟨j_c, hj⟩)))
    · exact Set.disjoint_left.mp hO hpt (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨ky, hyl⟩,
        by rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j_c, hj⟩)⟩))))
  have hLowE (i : Bool × S2BPuncIdx Sel) (z : Euc4)
      (hz : (S1.ρ (cdxAstra25_partnerBase Sel i.2)).1 < ‖(euc4ToEuc2Prod z).2‖ ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ swFinal04_R_mid hEx (cdxAstra25_partnerBase Sel i.2) ∧
        ‖(euc4ToEuc2Prod z).1 - ((swFinal04_z_p hEx i).1 +
          swP1MidJ_02D1_shearBump (swFinal04_R_sync hEx (cdxAstra25_partnerBase Sel i.2))
            (swFinal04_R_mid hEx (cdxAstra25_partnerBase Sel i.2)) ‖(euc4ToEuc2Prod z).2‖ •
            q.φ_cut (cdxAstra25_partnerBase Sel i.2) ((R i.1).num.offset i.2) (euc4ToEuc2Prod z).2)‖ ≤ 2 * swFinal04_ρ_cap hEx i) :
      let l := cdxAstra25_partnerBase Sel i.2
      ‖(euc4ToEuc2Prod z).1 - (q.x_l l).1‖ ≤ q.δ_far l / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ swFinal04_R_mid hEx l := by
    intro l; rcases hz with ⟨_, hv, hsh⟩; have hE := swFinal04_eps_post_props hEx l
    have hαm : (R i.1).num.offset i.2 ∈ ball (0 : ℝ) (q.α_cut l) := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ((R i.1).num.offset_pos i.2)]
      exact (hPr.hGood.h04A.hCut i).trans_lt (hPr.hP.hcut_lt_αcut l)
    have hσ := swP1MidJ_02D1_shearBump_mem_Icc (swFinal04_R_sync hEx l) (swFinal04_R_mid hEx l) ‖(euc4ToEuc2Prod z).2‖
    set sv := swP1MidJ_02D1_shearBump (swFinal04_R_sync hEx l) (swFinal04_R_mid hEx l) ‖(euc4ToEuc2Prod z).2‖ •
      q.φ_cut l ((R i.1).num.offset i.2) (euc4ToEuc2Prod z).2
    have hσφ : ‖sv‖ ≤ q.L_φ l * swFinal04_R_mid hEx l := by
      dsimp only [sv]; rw [norm_smul, Real.norm_of_nonneg hσ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hσ.2).trans
        ((hPr.hφ_bd l _ hαm _ (mem_closedBall_zero_iff.mpr (hv.trans hE.2.2.2.2.2.2.2.1))).trans
          (mul_le_mul_of_nonneg_left hv (hPr.hP.hLφ_pos l).le))
    have hRm0 : 0 < swFinal04_R_mid hEx l := by have := (S1.ρ l).2.1; change 0 < (1 + swFinal04_ε_post hEx l) * (S1.ρ l).1; nlinarith [hE.1]
    have hLφRm : q.L_φ l * swFinal04_R_mid hEx l < q.δ_far l / 4 := by linarith [hE.2.2.2.2.2.2.2.2.2.1]
    have hEq : (euc4ToEuc2Prod z).1 - (q.x_l l).1 =
        ((euc4ToEuc2Prod z).1 - ((swFinal04_z_p hEx i).1 + sv)) + sv + ((swFinal04_z_p hEx i).1 - (q.x_l l).1) := by abel
    have h1 := norm_add_le (((euc4ToEuc2Prod z).1 - ((swFinal04_z_p hEx i).1 + sv)) + sv) ((swFinal04_z_p hEx i).1 - (q.x_l l).1)
    have h2 := norm_add_le ((euc4ToEuc2Prod z).1 - ((swFinal04_z_p hEx i).1 + sv)) sv
    have hρi : swFinal04_ρ_cap hEx i ≤ q.δ_far l / 16 := (hρpt i).2.1
    have hzi : ‖(swFinal04_z_p hEx i).1 - (q.x_l l).1‖ < q.δ_far l / 8 := hPr.hz_near i
    rw [← hEq] at h1; exact ⟨by linarith, hv⟩
  have hLowS (i : Bool × S2BPuncIdx Sel) : swFinal04_K_low_static hEx i ⊆ swFinal04_K_cyl_full hEx (cdxAstra25_partnerBase Sel i.2) := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hLowE i z hz, rfl⟩
  have hSamePW (l : Qv.Q.S.κ) :
      Pairwise (Disjoint on fun p : {i : Bool × S2BPuncIdx Sel // cdxAstra25_partnerBase Sel i.2 = l} =>
        {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ ≤ swFinal04_R_mid hEx l ∧
          ‖(euc4ToEuc2Prod z).1 - ((swFinal04_z_p hEx p.1).1 +
            swP1MidJ_02D1_shearBump (swFinal04_R_sync hEx l) (swFinal04_R_mid hEx l) ‖(euc4ToEuc2Prod z).2‖ •
              q.φ_cut l ((R p.1.1).num.offset p.1.2) (euc4ToEuc2Prod z).2)‖ ≤ 2 * swFinal04_ρ_cap hEx p.1}) := by
    have hE := swFinal04_eps_post_props hEx l
    have hα_ball : ∀ p : {i : Bool × S2BPuncIdx Sel // cdxAstra25_partnerBase Sel i.2 = l},
        (R p.1.1).num.offset p.1.2 ∈ ball (0 : ℝ) (q.α_cut l) := fun p => by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ((R p.1.1).num.offset_pos p.1.2)]
      have h := (hPr.hGood.h04A.hCut p.1).trans_lt (hPr.hP.hcut_lt_αcut _); rwa [p.2] at h
    refine swFinal_groupC_lowPoleZone_pairwiseDisjoint_of_lip
      (fun p r hEq => by by_contra hne; exact (swFinal03_sameBase_offset_and_pole_ne hPr.hGood (Subtype.coe_ne_coe.mpr hne) (p.2.trans r.2.symm)).2.2 hEq)
      (hPr.hP.hcz_pos l) (hPr.hP.hLαv_pos l).le hE.2.2.2.2.2.2.2.1
      (fun p r => by have h := hPr.hcz_sep p.1 r.1 (p.2.trans r.2.symm); rwa [p.2] at h)
      (fun p r v hv => hPr.hφ_lip l _ (hα_ball p) _ (hα_ball r) v (mem_closedBall_zero_iff.mpr hv))
      (fun t => swP1MidJ_02D1_shearBump_mem_Icc _ _ t) hE.2.2.2.2.2.2.2.2.1
      (fun p r hpr => by have h := hρsep p.1 r.1 (Subtype.coe_ne_coe.mpr hpr) (p.2.trans r.2.symm); rwa [p.2] at h)
  refine ⟨hρpt, hCyl, S1.B.N_lf.subset fun l => (hCyl l).2.2.1.trans (inter_subset_left.trans interior_subset), fun i => ?_, ?_, ?_, ?_⟩
  · let l := cdxAstra25_partnerBase Sel i.2
    refine ⟨hLowS i, (hLowS i).trans (((hCyl l).2.2.1.trans inter_subset_right).trans
        ((Qv.Q.cornerChart l).chart.imgOpenBall_subset_imgBall.trans (swFinalRoom01_cornerBall_sub_ownerN_br Sel R i))),
      (hCyl l).2.2.2.1.mono_left (hLowS i), fun m => ?_⟩
    by_cases hml : m = l
    · subst hml; rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hS1; rw [S1.stage1_thickening_eq] at hS1
      have hSub := hLowE i z hz
      rcases hS1 with hRet | hTor
      · rw [show z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) by rw [Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]] at hRet
        exact (swFinal04_eps_post_props hEx l).2.2.2.2.2.2.2.2.2.2 _ _ hSub.1 hSub.2 |>.1.2.2 hz.1 hRet
      · exact Set.disjoint_left.mp (hCyl l).2.2.2.1 ⟨z, hSub, rfl⟩ (Or.inl (Or.inr hTor))
    · exact ((hCyl l).2.2.2.1.mono_left (hLowS i)).mono_right fun y hy => Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨m, hml⟩, hy⟩)))
  · intro i j hij; dsimp only [Function.onFun]
    by_cases hl : cdxAstra25_partnerBase Sel i.2 = cdxAstra25_partnerBase Sel j.2
    · rw [Set.disjoint_left]; rintro _ ⟨zi, hzi, rfl⟩ hyj; let l := cdxAstra25_partnerBase Sel i.2
      have hyj' : (Qv.Q.S.whitney l).extMap zi ∈ swFinal04_K_low_static hEx j := hyj
      unfold swFinal04_K_low_static at hyj'; rw [← hl] at hyj'; rcases hyj' with ⟨zj, hzj, hEq⟩
      have hE := swFinal04_eps_post_props hEx l
      have hB : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1 - (q.x_l l).1‖ ≤ q.δ_far l / 2 → ‖(euc4ToEuc2Prod z).2‖ ≤ swFinal04_R_mid hEx l →
          z ∈ ball (euc2ProdToEuc4 ((q.x_l l).1, 0)) (q.δ_W l) := fun z hu hv => by
        have hsub : z - euc2ProdToEuc4 ((q.x_l l).1, 0) =
            euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - (q.x_l l).1, (euc4ToEuc2Prod z).2) := by
          calc z - euc2ProdToEuc4 ((q.x_l l).1, 0)
              = euc2ProdToEuc4 (euc4ToEuc2Prod z) - euc2ProdToEuc4 ((q.x_l l).1, 0) := by rw [euc2ProdToEuc4_euc4ToEuc2Prod]
            _ = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - (q.x_l l).1, (euc4ToEuc2Prod z).2) := by
                ext k; fin_cases k <;> simp [euc2ProdToEuc4]
        rw [mem_ball, dist_eq_norm, hsub]
        have hRm0 : 0 < swFinal04_R_mid hEx l := by have := (S1.ρ l).2.1; change 0 < (1 + swFinal04_ε_post hEx l) * (S1.ρ l).1; nlinarith [hE.1]
        have hRm : swFinal04_R_mid hEx l < q.δ_far l / 4 := by nlinarith [hE.2.2.2.2.2.2.2.2.2.1, hPr.hP.hLφ_pos l]
        linarith [sw04_nprod ((euc4ToEuc2Prod z).1 - (q.x_l l).1) (euc4ToEuc2Prod z).2, hPr.hP.hδfar_le l, hPr.hP.hδfar_pos l]
      have hzi_s := hLowE i zi hzi
      have hzj_s : ‖(euc4ToEuc2Prod zj).1 - (q.x_l l).1‖ ≤ q.δ_far l / 2 ∧ ‖(euc4ToEuc2Prod zj).2‖ ≤ swFinal04_R_mid hEx l := by
        have h := hLowE j zj (by rw [← hl]; exact hzj); rwa [← hl] at h
      have hz_eq := hPr.hW_inj l (hB zj hzj_s.1 hzj_s.2) (hB zi hzi_s.1 hzi_s.2) hEq; subst hz_eq
      exact Set.disjoint_left.mp (hSamePW l (show (⟨i, rfl⟩ : {p // cdxAstra25_partnerBase Sel p.2 = l}) ≠ ⟨j, hl.symm⟩ from
        fun h => hij (congrArg Subtype.val h))) ⟨hzi.2.1, hzi.2.2⟩ ⟨hzj.2.1, hzj.2.2⟩
    · exact (S1.B.N_separated hl).mono ((hLowS i).trans ((hCyl _).2.2.1.trans (inter_subset_left.trans interior_subset)))
        ((hLowS j).trans ((hCyl _).2.2.1.trans (inter_subset_left.trans interior_subset)))
  · intro x; obtain ⟨U, hU, hfin⟩ := S1.B.N_lf x; refine ⟨U, hU, ?_⟩
    exact (hfin.biUnion fun l _ => Set.finite_univ.prod (partnerBase_finite Sel l)).subset fun i ⟨y, hyK, hyU⟩ =>
      mem_biUnion ⟨y, interior_subset ((hCyl _).2.2.1 (hLowS i hyK)).1, hyU⟩ ⟨mem_univ _, rfl⟩
  · intro i R_in ρ_w u v l hRin hρw hv1 hv2 hsh
    refine ⟨euc2ProdToEuc4 ((swFinal04_z_p hEx i).1 + u, v), ?_, rfl⟩
    simp only [mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨hRin.trans_le hv1, hv2, ?_⟩
    rw [show ((swFinal04_z_p hEx i).1 + u) - ((swFinal04_z_p hEx i).1 + swP1MidJ_02D1_shearBump (swFinal04_R_sync hEx l)
      (swFinal04_R_mid hEx l) ‖v‖ • q.φ_cut l ((R i.1).num.offset i.2) v) =
      u - swP1MidJ_02D1_shearBump (swFinal04_R_sync hEx l) (swFinal04_R_mid hEx l) ‖v‖ • q.φ_cut l ((R i.1).num.offset i.2) v by abel]
    linarith

end FrozenBackbone

#print axioms Poincare4DModern.Core.swFinal04_exists
#print axioms Poincare4DModern.Core.swFinal04_props
#print axioms Poincare4DModern.Core.swFinal04_W_str_props
#print axioms Poincare4DModern.Core.swFinal04_exists_eps_post
#print axioms Poincare4DModern.Core.swFinal04_eps_post_props
#print axioms Poincare4DModern.Core.swFinal04_K_low_static_and_shell_props

end Poincare4DModern.Core
