/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Batteries.Tactic.OpenPrivate
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_ChainDAGToHP1Av34D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_ConcreteOutgoingTubeB_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# `CLAUDE-CMD-43` Step 0A: Core-Graph Interface, Shear/Compactness Helpers & Ret-Cyl/Rim Setup
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step0EnvA_4D`)

Slice 1 (`≤ 30 KB`) of the Step-0 `SwFinal99BStep0Env` builder: defines `SwFinal99BStep0CoreGraph`,
shear/bump/`d_thin` helpers, and `sw99BS0_retAndRim_setup` (pairwise-disjoint open rooms for
`rCyl_e l`, delayed rim collars `r_exp i`, and `SwFinal_InstC_ConcreteOutgoingTubeB_4D.hCyl_clear`).
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

open private partnerBase_finite from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D
open private swOutEnv_isCompact_eucBox swOutEnv_scale_torusChordMap
  from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_OutEnv_StaticPoleBoxEnvelope4D

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Step0EnvA

local notation "e2p" => euc4ToEuc2Prod
local notation "p2e" => euc2ProdToEuc4
local notation "pB" => cdxAstra25_partnerBase
local notation "rCyl" => swFinalOutEnv_retCyl
local notation "TD" => swFinalThinDonor
local notation "own" => swFinalGroupF_owner
local notation "Nbr" => swFinalRoom01_N_br

/-- Pure-`Qv` core-graph & angular-reserve witness tying `φ_cut` directly to the donor core
`H_don (q, 0)` (exported by `SwP1MidJ_02D` / `SwFinal_InstC_01`). -/
structure SwFinal99BStep0CoreGraph
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    (r_res cut_extra α_cut δ_W δ_far : Qv.Q.S.κ → ℝ)
    (x₀ : Qv.Q.S.κ → ClosedD2) (a_k : Qv.Q.S.κ → Euc 2 → Euc 2)
    (φ_cut : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2) : Prop where
  hφ_cont : ∀ l, ∀ α ∈ ball (0 : ℝ) (α_cut l), Continuous (φ_cut l α)
  hW_bij : ∀ l, ∀ w ∈ ball (p2e ((x₀ l).1, 0)) (δ_W l),
    Bijective (fderiv ℝ (chartAt Euc4 ((Qv.Q.S.whitney l).extMap w) ∘ (Qv.Q.S.whitney l).extMap) w)
  hzp_pos : ∀ l {α w : ℝ}, 0 < α → α ≤ cut_extra l →
    ∀ (hα : |α| ≤ 1 / 16) (hw0 : 0 < w) (hw : w ≤ 1 / 32)
      (T : SwarmV5.SwarmLiftedParallelTorus Qv l false α w hα hw0 hw) (z : ClosedD2),
      (Qv.Q.S.whitney l).core z = T.torusMap (torusChordMap 0) → 0 < ‖z.1 - (x₀ l).1‖
  hZfar : ∃ Z_far : Set M,
    (∀ l, Disjoint ((Qv.Q.S.whitney l).extMap '' ball (p2e ((x₀ l).1, 0)) (δ_far l)) Z_far) ∧
    (∀ l {α w : ℝ}, 0 < α → α ≤ cut_extra l →
      ∀ (hw0 : 0 < w), w ≤ α / 8 → ∀ (hα : |α| ≤ 1 / 16) (hw32 : w ≤ 1 / 32)
        (T : SwarmV5.SwarmLiftedParallelTorus Qv l false α w hα hw0 hw32) (z_α : ClosedD2),
        (Qv.Q.S.whitney l).core z_α = T.torusMap (torusChordMap 0) →
        ∀ q : Euc 2, ‖q‖ ≤ 1 / 4 →
          let y := ((T.torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap) (p2e (q, 0))
          (r_res l ≤ ‖q‖ ∧ y ∈ Z_far) ∨
          (∃ w_i ∈ ball (p2e ((x₀ l).1, 0)) (δ_W l),
            y = (Qv.Q.S.whitney l).extMap w_i ∧
            (e2p w_i).1 = z_α.1 + φ_cut l α (e2p w_i).2 + (a_k l (e2p w_i).2 - (x₀ l).1)))

def sw99BS0_mkShear (x₀ : ClosedD2) (a_k : Euc 2 → Euc 2) (ha : ContDiff ℝ ∞ a_k) :
    SmoothEucDiffeo 4 where
  toEquiv :=
    { toFun := fun z => p2e (euc4FstCLM z + (a_k (euc4SndCLM z) - x₀.1), euc4SndCLM z)
      invFun := fun z => p2e (euc4FstCLM z - (a_k (euc4SndCLM z) - x₀.1), euc4SndCLM z)
      left_inv := fun z => by
        dsimp only
        have h1 : euc4FstCLM (p2e (euc4FstCLM z + (a_k (euc4SndCLM z) - x₀.1), euc4SndCLM z)) =
            euc4FstCLM z + (a_k (euc4SndCLM z) - x₀.1) := by
          change (e2p (p2e _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have h2 : euc4SndCLM (p2e (euc4FstCLM z + (a_k (euc4SndCLM z) - x₀.1), euc4SndCLM z)) =
            euc4SndCLM z := by
          change (e2p (p2e _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [h1, h2, add_sub_cancel_right]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
      right_inv := fun z => by
        dsimp only
        have h1 : euc4FstCLM (p2e (euc4FstCLM z - (a_k (euc4SndCLM z) - x₀.1), euc4SndCLM z)) =
            euc4FstCLM z - (a_k (euc4SndCLM z) - x₀.1) := by
          change (e2p (p2e _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have h2 : euc4SndCLM (p2e (euc4FstCLM z - (a_k (euc4SndCLM z) - x₀.1), euc4SndCLM z)) =
            euc4SndCLM z := by
          change (e2p (p2e _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [h1, h2, sub_add_cancel]; exact euc2ProdToEuc4_euc4ToEuc2Prod z }
  contDiff_toFun := euc2ProdToEuc4CLM.contDiff.comp
    ((euc4FstCLM.contDiff.add ((ha.comp euc4SndCLM.contDiff).sub contDiff_const)).prodMk euc4SndCLM.contDiff)
  contDiff_invFun := euc2ProdToEuc4CLM.contDiff.comp
    ((euc4FstCLM.contDiff.sub ((ha.comp euc4SndCLM.contDiff).sub contDiff_const)).prodMk euc4SndCLM.contDiff)

lemma sw99BS0_shearBump_top {R_sync R_mid : ℝ} (h0 : 0 < R_sync) (hlt : R_sync < R_mid) :
    swP1MidJ_02D1_shearBump R_sync R_mid R_mid = 1 := by
  unfold swP1MidJ_02D1_shearBump; dsimp only
  have hden : 0 < (R_sync + 3 * (R_mid - R_sync) / 4) ^ 2 - (R_sync + (R_mid - R_sync) / 4) ^ 2 := by nlinarith
  exact Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr (by nlinarith))

lemma sw99BS0_exists_dThin {M : Type} [MetricSpace M]
    {f : Euc4 → M} (hf : ContinuousOn f {w : Euc4 | ‖(e2p w).1‖ ≤ 1 / 4 ∧ ‖(e2p w).2‖ ≤ 1})
    {U : Set M} (hU : IsOpen U)
    (hCore : f '' {w : Euc4 | ‖(e2p w).1‖ ≤ 1 / 4 ∧ (e2p w).2 = 0} ⊆ U) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 / 2 ∧
      f '' {w : Euc4 | ‖(e2p w).1‖ ≤ 1 / 4 ∧ ‖(e2p w).2‖ ≤ d} ⊆ U := by
  classical
  let B : Set Euc4 := {w : Euc4 | ‖(e2p w).1‖ ≤ 1 / 4 ∧ ‖(e2p w).2‖ ≤ 1}
  let C₀ : Set Euc4 := {w : Euc4 | ‖(e2p w).1‖ ≤ 1 / 4 ∧ (e2p w).2 = 0}
  have hB_cpt : IsCompact B := by simpa [B] using swOutEnv_isCompact_eucBox 0 (1 / 4) 1
  have hC₀_cl : IsClosed C₀ :=
    (isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
      (isClosed_eq euc4SndCLM.continuous continuous_const)
  have hC₀_cpt : IsCompact C₀ := hB_cpt.of_isClosed_subset hC₀_cl fun w hw => ⟨hw.1, by simp [hw.2]⟩
  have hBad_cl : IsClosed (B ∩ f ⁻¹' Uᶜ) :=
    Set.inter_comm (f ⁻¹' Uᶜ) B ▸ hf.preimage_isClosed_of_isClosed hB_cpt.isClosed hU.isClosed_compl
  have hC₀_open : C₀ ⊆ (B ∩ f ⁻¹' Uᶜ)ᶜ := fun w hw hbad => hbad.2 (hCore ⟨w, hw, rfl⟩)
  obtain ⟨δ, hδ0, hδ_sub⟩ := hC₀_cpt.exists_thickening_subset_open hBad_cl.isOpen_compl hC₀_open
  refine ⟨min (1 / 2) (δ / 2), lt_min (by norm_num) (half_pos hδ0), min_le_left _ _, ?_⟩
  rintro _ ⟨w, ⟨hq, hv⟩, rfl⟩
  have hwB : w ∈ B := ⟨hq, hv.trans ((min_le_left _ _).trans (by norm_num))⟩
  let w₀ : Euc4 := p2e ((e2p w).1, 0)
  have hw₀C : w₀ ∈ C₀ := ⟨by simpa [w₀, euc4ToEuc2Prod_euc2ProdToEuc4] using hq,
    by simp [w₀, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
  have hdist : dist w w₀ < δ := by
    rw [dist_eq_norm]
    have hsub : w - w₀ = p2e (0, (e2p w).2) := by
      calc w - w₀ = euc2ProdToEuc4CLM (e2p w) - euc2ProdToEuc4CLM ((e2p w).1, 0) := by
            rw [show euc2ProdToEuc4CLM (e2p w) = w from euc2ProdToEuc4_euc4ToEuc2Prod w]; rfl
        _ = euc2ProdToEuc4CLM (e2p w - ((e2p w).1, 0)) := (map_sub _ _ _).symm
        _ = p2e (0, (e2p w).2) := by simp [Prod.sub_def]; rfl
    have hnw : ‖w - w₀‖ = ‖(e2p w).2‖ := by
      rw [hsub, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
    rw [hnw]; exact hv.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ0))
  by_contra hnot
  exact hδ_sub (Metric.mem_thickening_iff.mpr ⟨w₀, hw₀C, hdist⟩) ⟨hwB, hnot⟩

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Produces delayed rim collars `r_exp i`, post-`S1` thickening `ε_post l` (with `hCyl_clear`),
and pairwise-disjoint open rooms `W_ret l ⊇ rCyl_e l` clearing all Stage-1/cap/donor obstacles. -/
theorem sw99BS0_retAndRim_setup
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {r_res ρ_user cut_extra α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ}
    {b_q b_w_base : Qv.Q.S.κ → Bool} {x₀ : Qv.Q.S.κ → ClosedD2} {δ₀ ρ_graph : Qv.Q.S.κ → ℝ}
    {a_k : Qv.Q.S.κ → Euc 2 → Euc 2} {φ_cut : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2}
    (hQv : SwFinal99BQvGraphClamp (hLift := hLift) r_res ρ_user cut_extra α_cut r_pole R_col r_unell
      δ_W δ_far c_z L_φ L_αv b_q b_w_base x₀ δ₀ ρ_graph a_k φ_cut)
    {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq)) (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA : SwFinal99BThinCap R false} {CB : SwFinal99BThinCap R true} {b_clif : Qv.Q.S.κ → ℝ}
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA CB b_clif) :
    let J_don := Bool × S2BPuncIdx Sel
    let AllCores : Set M := ⋃ y, range (G.C y).disc.core
    let AllTori : Set M := ⋃ k : Qv.Q.S.κ, ⋃ j : Fin (S1.C k).g, (S1.t k).torusMap j '' modelPuncturedTorus4D
    let r_u : Qv.Q.S.κ → ℝ := fun l => 2 * δ₀ l
    ∃ (r_exp : J_don → ℝ) (ε_post : Qv.Q.S.κ → ℝ) (W_ret : Qv.Q.S.κ → Set M),
      (∀ i : J_don, ContinuousOn ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
        {w : Euc4 | ‖(e2p w).1‖ ≤ 1 / 4 ∧ ‖(e2p w).2‖ ≤ 1}) ∧
      (∀ i : J_don, IsCompact (TD R i) ∧ Disjoint (TD R i) AllTori) ∧
      (∀ i : J_don, r_unell (pB Sel i.2) < r_exp i ∧ r_exp i < 1 / 4 ∧
        IsCompact (swFinal99BDonRim R r_exp i) ∧ Disjoint (swFinal99BDonRim R r_exp i) AllTori ∧
        swFinal99BDonRim R r_exp i ⊆ sub24_08F2_donorPuncBox ((R i.1).torus i.2)) ∧
      (∀ l : Qv.Q.S.κ, 0 < ε_post l ∧ ε_post l < 1 / 2) ∧
      Pairwise (Disjoint on W_ret) ∧
      (∀ l : Qv.Q.S.κ,
        let rCyl_e := rCyl Qv l (x₀ l) (r_u l) ((1 + ε_post l) * (S1.ρ l).1)
        rCyl_e ⊆ W_ret l ∧ Disjoint rCyl_e AllCores ∧ Disjoint rCyl_e AllTori ∧
        Disjoint rCyl_e (swFinalTopAll CA CB) ∧
        (∀ i : J_don, Disjoint rCyl_e (TD R i)) ∧
        (∀ i : J_don, Disjoint rCyl_e (swFinal99BDonRim R r_exp i)) ∧
        (∀ i : J_don, pB Sel i.2 ≠ l → Disjoint rCyl_e (swFinalE1FullDonor R i)) ∧
        (∀ i : J_don, pB Sel i.2 = l → rCyl_e ⊆ Nbr Sel R (own Sel i))) ∧
      (∀ l : Qv.Q.S.κ, ∀ u ∈ closedBall (x₀ l).1 (r_u l),
        ∀ v : Euc 2, (S1.ρ l).1 < ‖v‖ → ‖v‖ ≤ (1 + ε_post l) * (S1.ρ l).1 →
          let y := (Qv.Q.S.whitney l).extMap (p2e (u, v))
          y ∈ interior (S1.B.N l) ∧ (∀ i : J_don, pB Sel i.2 = l → y ∈ Nbr Sel R (own Sel i)) ∧
          y ∉ swFinalTopAll CA CB ∧ y ∉ AllCores ∧ (∀ j : J_don, y ∉ TD R j) ∧
          (∀ j : J_don, pB Sel j.2 ≠ l → y ∉ swFinalE1FullDonor R j) ∧
          (∀ j : J_don, pB Sel j.2 = l → y ∉ swGroupCReserveCollar ((R j.1).torus j.2) (r_res l)) ∧
          (y ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l → ∀ x, y ∉ swFinalSlotObs sep x)) := by
  classical
  intro J_don AllCores AllTori r_u
  have hP := hQv.hP; have hδ₀0 (l : Qv.Q.S.κ) : 0 < δ₀ l := (hQv.hS2B l).2.1
  have hFin_fib (l : Qv.Q.S.κ) : Finite {i : J_don // pB Sel i.2 = l} :=
    Set.Finite.to_subtype (s := {i : J_don | pB Sel i.2 = l})
      ((Set.finite_univ.prod (partnerBase_finite Sel l)).subset fun i hi => ⟨trivial, hi⟩)
  have hAllCores_cl : IsClosed AllCores :=
    (G.lf.subset fun y => (G.C y).disc.range_core_subset).isClosed_iUnion
      fun y => (isCompact_range (G.C y).disc.core.continuous).isClosed
  have hAllTori_cl : IsClosed AllTori :=
    ((s2b_stage1_thickening_lf S1).subset fun k => by rw [S1.stage1_thickening_eq k]; exact subset_union_right).isClosed_iUnion
      fun k => isClosed_iUnion_of_finite fun j =>
        (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          (((S1.t k).htor_cd j).continuousOn.mono ((S1.t k).htor_dom j))).isClosed
  have hTopAll_cl : IsClosed (swFinalTopAll CA CB) := (swV3BSub32_04B_topAll_isClosed_and_clear hGood.h04A).1
  have hFull_cl (i : J_don) : IsClosed (swFinalE1FullDonor R i) :=
    (SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.image_of_continuousOn
      (((R i.1).torus i.2).htor_cd.continuousOn.mono ((R i.1).torus i.2).htor_dom_full)).isClosed
  have hTD_cpt (i : J_don) : IsCompact (TD R i) :=
    s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((R i.1).torus i.2).htor_cd.continuousOn.comp
        ((contDiffOn_torusNormalScale (1 / 2)).continuousOn.mono modelPuncturedTorus4D_subset_openDom)
        fun _ hz => ((R i.1).torus i.2).htor_dom_full
          (modelPuncturedTorus4D_subset_swarmFullThickTorus4D (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz)))
  have hAllTD_cl : IsClosed (⋃ i : J_don, TD R i) :=
    (hGood.h04A.hR_lf.subset fun i => swFinalRoom01_thinDonor_sub_full R i).isClosed_iUnion fun i => (hTD_cpt i).isClosed
  have hHdon_cont (i : J_don) :
      ContinuousOn ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
        {w : Euc4 | ‖(e2p w).1‖ ≤ 1 / 4 ∧ ‖(e2p w).2‖ ≤ 1} := by
    have hcm : ContinuousOn torusChordMap {w : Euc4 | ‖(e2p w).1‖ ≤ 1 / 4 ∧ ‖(e2p w).2‖ ≤ 1} :=
      contDiffOn_torusChordMap.continuousOn.mono fun w hw => by show ‖(e2p w).1‖ < 2; linarith [hw.1]
    have hsc : ContinuousOn (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) swarmFullThickTorus4D :=
      (((R i.1).torus i.2).htor_cd.continuousOn.mono ((R i.1).torus i.2).htor_dom_full).comp
        ((contDiffOn_torusNormalScale (1 / 2)).continuousOn.mono fun _ hx => (swarmFullThickTorus4D_subset_openDom hx).1)
        fun _ ⟨θ, φ, v, hθ, hφ, hv, hEq⟩ => by
          subst hEq; rw [torusNormalScale_torusThickMap hθ hφ hv]
          exact ⟨θ, φ, (1 / 2 : ℝ) • v, hθ, hφ, by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; nlinarith [norm_nonneg v], rfl⟩
    exact hsc.comp hcm fun w hw => by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod w]; exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (hw.1.trans (by norm_num)) hw.2
  have hBdry_sub_TD (i : J_don) :
      ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap) ''
        {w : Euc4 | ‖(e2p w).1‖ = 1 / 4 ∧ ‖(e2p w).2‖ ≤ 1} ⊆ TD R i := by
    rintro _ ⟨w, ⟨hq, hv⟩, rfl⟩
    have hq0 : |(e2p w).1 0| ≤ 2 := by have := PiLp.norm_apply_le (e2p w).1 0; rw [Real.norm_eq_abs] at this; linarith
    have hq1 : |(e2p w).1 1| ≤ 2 := by have := PiLp.norm_apply_le (e2p w).1 1; rw [Real.norm_eq_abs] at this; linarith
    refine ⟨torusChordMap w, ⟨((⟨chordS1 ((e2p w).1 0), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq0)⟩,
      ⟨chordS1 ((e2p w).1 1), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq1)⟩),
      ⟨(e2p w).2, mem_closedBall_zero_iff.mpr hv⟩), ?_, rfl⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ ‖chordS1 ((e2p w).1 0) - torusBaseE0‖ ^ 2 + ‖chordS1 ((e2p w).1 1) - torusBaseE0‖ ^ 2 ∧ True
    rw [norm_sq_chordS1_sub_e0 hq0, norm_sq_chordS1_sub_e0 hq1]
    have hsq : (e2p w).1 0 ^ 2 + (e2p w).1 1 ^ 2 = ‖(e2p w).1‖ ^ 2 := by
      have h := (EuclideanSpace.norm_sq_eq (e2p w).1).symm; rw [Fin.sum_univ_two] at h; simpa [Real.norm_eq_abs, sq_abs] using h
    rw [hsq, hq]; norm_num
  have hTD_tori (i : J_don) : Disjoint (TD R i) AllTori :=
    (hGood.h04A.hDon i).2.2.2.2.2.1.mono_right fun _ hy => by
      rcases mem_iUnion.mp hy with ⟨k, hk⟩
      exact Or.inl (Or.inl (mem_iUnion.mpr ⟨k, by rw [S1.stage1_thickening_eq k]; exact Or.inr hk⟩))
  have hRexp_ex (i : J_don) : ∃ r_e : ℝ, r_unell (pB Sel i.2) < r_e ∧ r_e < 1 / 4 ∧
      Disjoint (swFinal99BDonRim R (fun _ => r_e) i) AllTori := by
    obtain ⟨r_e, hlo, hhi, hsub⟩ := swFinalOutEnv_exists_rimCollar_rExp (hHdon_cont i)
      ((hP.hrunell_lt _).trans (by norm_num)) hAllTori_cl.isOpen_compl ((hBdry_sub_TD i).trans (disjoint_left.mp (hTD_tori i)))
    exact ⟨r_e, hlo, hhi, disjoint_left.mpr fun _ hy => hsub hy⟩
  choose r_exp hr_lo hr_hi hRim_tori using hRexp_ex
  have hRim_cpt (i : J_don) : IsCompact (swFinal99BDonRim R r_exp i) := by
    have hcl : IsClosed {w : Euc4 | r_exp i ≤ ‖(e2p w).1‖ ∧ ‖(e2p w).1‖ ≤ 1 / 4 ∧ ‖(e2p w).2‖ ≤ 1} :=
      (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter (isClosed_le euc4SndCLM.continuous.norm continuous_const))
    exact ((by simpa using swOutEnv_isCompact_eucBox 0 (1 / 4) 1 :
        IsCompact {w : Euc4 | ‖(e2p w).1‖ ≤ 1 / 4 ∧ ‖(e2p w).2‖ ≤ 1}).of_isClosed_subset hcl
      fun _ hw => ⟨hw.2.1, hw.2.2⟩).image_of_continuousOn ((hHdon_cont i).mono fun _ hw => ⟨hw.2.1, hw.2.2⟩)
  have hRim_sub_punc (i : J_don) : swFinal99BDonRim R r_exp i ⊆ sub24_08F2_donorPuncBox ((R i.1).torus i.2) := by
    have hSub := sub24_08F2_thinChordBox_subset_donorPuncBox ((R i.1).torus i.2) (d := 1 / 2) (by norm_num) (by norm_num)
    rintro _ ⟨w, ⟨_, hq, hv⟩, rfl⟩; exact hSub ⟨w, ⟨hq, hv⟩, rfl⟩
  have hAllRim_cl : IsClosed (⋃ i : J_don, swFinal99BDonRim R r_exp i) :=
    (hGood.h04A.hR_lf.subset fun i => (hRim_sub_punc i).trans (sub24_08F2_donorPuncBox_subset_full _)).isClosed_iUnion
      fun i => (hRim_cpt i).isClosed
  have hRim_sub_Zres (i : J_don) : swFinal99BDonRim R r_exp i ⊆ Z_res := by
    rintro _ ⟨w, ⟨hlo, hq, hv⟩, rfl⟩; dsimp only [Function.comp_apply]
    rw [swOutEnv_scale_torusChordMap (hq.trans (by norm_num)) hv]
    refine hGood.h04A.hCont (pB Sel i.2) false ((R i.1).num.offset_pos i.2) ((R i.1).num.offset_le i.2)
      ((R i.1).num.width_pos i.2) ((R i.1).num.width_le i.2) ((R i.1).num.offset_bd i.2)
      ((R i.1).num.width_bd i.2) ((R i.1).torus i.2) ?_ ?_ ?_
    · rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hr_lo i, hP.hr_eq (pB Sel i.2), hP.hrunell_pos (pB Sel i.2)]
    · rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
    · rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num)]; nlinarith [norm_nonneg (e2p w).2]
  have ha_l (l : Qv.Q.S.κ) : ‖(x₀ l).1‖ + r_u l ≤ S1.B.a l := by
    dsimp only [r_u]; linarith [(hQv.hS2B l).2.2.2.2.1, (S1.B.a_room l).1, hδ₀0 l]
  have hstr_l (l : Qv.Q.S.κ) : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j + r_u l < ‖(x₀ l).1 - (S1.C l).u j‖ := fun j => by
    dsimp only [r_u]; linarith [(hQv.hS2B l).2.2.2.2.2.1 j, ((S1.δ l).2 j).2, hδ₀0 l]
  let K₀ : Qv.Q.S.κ → Set M := fun l => rCyl Qv l (x₀ l) (r_u l) (S1.ρ l).1
  have hK0_props (l : Qv.Q.S.κ) := swFinalOutEnv_retCyl_at_rho_clear_all hGood l (x₀ l) (ha_l l) (hstr_l l)
  have hK0_S1 (l : Qv.Q.S.κ) : K₀ l ⊆ (S1.T l).stage.toThickened.thickening :=
    (hK0_props l).1.trans (by rw [S1.stage1_thickening_eq l]; exact subset_union_left)
  let F_for (l : Qv.Q.S.κ) : Set M := ⋃ j : {j : J_don // pB Sel j.2 ≠ l}, swFinalE1FullDonor R j.1
  have hFfor_cl (l : Qv.Q.S.κ) : IsClosed (F_for l) :=
    (hGood.h04A.hR_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j => hFull_cl j.1
  let U_l (l : Qv.Q.S.κ) : Set M :=
    AllCoresᶜ ∩ AllToriᶜ ∩ (swFinalTopAll CA CB)ᶜ ∩
      (⋃ i : J_don, TD R i)ᶜ ∩ (⋃ i : J_don, swFinal99BDonRim R r_exp i)ᶜ ∩ (F_for l)ᶜ ∩
      (⋂ i : {i : J_don // pB Sel i.2 = l}, Nbr Sel R (own Sel i.1))
  have hUl_open (l : Qv.Q.S.κ) : IsOpen (U_l l) :=
    ((((((hAllCores_cl.isOpen_compl.inter hAllTori_cl.isOpen_compl).inter hTopAll_cl.isOpen_compl).inter
      hAllTD_cl.isOpen_compl).inter hAllRim_cl.isOpen_compl).inter (hFfor_cl l).isOpen_compl).inter
      (haveI := hFin_fib l; isOpen_iInter_of_finite fun i => (swFinalRoom01_N_br_props Sel R).1 _))
  have hK0_U (l : Qv.Q.S.κ) : K₀ l ⊆ U_l l := fun y hy => by
    obtain ⟨hret, htor, hcor, _, htop, _, hN⟩ := hK0_props l
    refine ⟨⟨⟨⟨⟨⟨disjoint_left.mp hcor hy, fun hT => ?_⟩, disjoint_left.mp htop hy⟩, fun hD => ?_⟩,
      fun hR => ?_⟩, fun hF => ?_⟩, mem_iInter.mpr fun i => hN i.1 i.2 hy⟩
    · rcases mem_iUnion.mp hT with ⟨k, hk⟩; rcases mem_iUnion.mp hk with ⟨j, hj⟩
      exact disjoint_left.mp (htor k j) hy hj
    · rcases mem_iUnion.mp hD with ⟨j, hj⟩
      exact disjoint_left.mp (hGood.h04A.hDon j).2.2.2.2.2.1 hj (Or.inl (Or.inl (mem_iUnion.mpr ⟨l, hK0_S1 l hy⟩)))
    · rcases mem_iUnion.mp hR with ⟨j, hj⟩
      exact disjoint_left.mp (hGood.h04A.hRet l) (hret hy) (hRim_sub_Zres j hj)
    · rcases mem_iUnion.mp hF with ⟨⟨j, hjne⟩, hj⟩
      exact disjoint_left.mp (hGood.hForRet_clear_car j l hjne.symm) hj (hret hy)
  obtain ⟨W_ret, hWret_open, hK0_Wret, hWret_U, hWret_pw, _⟩ :=
    swFinal_exists_pairwiseDisjoint_lf_openRooms K₀ U_l
      (fun l => (swFinalOutEnv_retCyl_isCompact Qv l (x₀ l) (r_u l) (S1.ρ l).1).isClosed)
      (fun l m hlm => ((hK0_props l).2.2.2.2.2.1 m hlm.symm).mono_right (hK0_S1 m))
      ((s2b_stage1_thickening_lf S1).subset hK0_S1) hUl_open hK0_U
  choose ε_ret hεr0 hεr12 hRet_W0 using fun l : Qv.Q.S.κ =>
    swFinalOutEnv_compact_radial_thicken (Qv.Q.S.whitney l).contMDiff_extMap.continuous
      (x₀ l).1 (S1.ρ l).2.1 (hWret_open l) (hK0_Wret l)
  choose ε_cyl hεc0 _ hCyl_spec using fun l : Qv.Q.S.κ =>
    swFinalInstC_cylClear_epsPost hEx.toFull hGood l (x₀ l) (ha_l l) (hstr_l l)
  let ε_post : Qv.Q.S.κ → ℝ := fun l => min (ε_ret l) (ε_cyl l)
  have hRet_W (l : Qv.Q.S.κ) : rCyl Qv l (x₀ l) (r_u l) ((1 + ε_post l) * (S1.ρ l).1) ⊆ W_ret l := by
    rintro _ ⟨z, ⟨hu, hv⟩, rfl⟩
    exact hRet_W0 l ⟨z, ⟨hu, hv.trans (mul_le_mul_of_nonneg_right (by linarith [min_le_left (ε_ret l) (ε_cyl l)]) (S1.ρ l).2.1.le)⟩, rfl⟩
  have hRet_U (l : Qv.Q.S.κ) : rCyl Qv l (x₀ l) (r_u l) ((1 + ε_post l) * (S1.ρ l).1) ⊆ U_l l :=
    (hRet_W l).trans (hWret_U l)
  refine ⟨r_exp, ε_post, W_ret, hHdon_cont, fun i => ⟨hTD_cpt i, hTD_tori i⟩,
    fun i => ⟨hr_lo i, hr_hi i, hRim_cpt i, hRim_tori i, hRim_sub_punc i⟩,
    fun l => ⟨lt_min (hεr0 l) (hεc0 l), (min_le_left _ _).trans_lt (hεr12 l)⟩, hWret_pw,
    fun l => ⟨hRet_W l, disjoint_left.mpr fun _ hy => (hRet_U l hy).1.1.1.1.1.1,
      disjoint_left.mpr fun _ hy => (hRet_U l hy).1.1.1.1.1.2,
      disjoint_left.mpr fun _ hy => (hRet_U l hy).1.1.1.1.2,
      fun i => disjoint_left.mpr fun _ hy hi => (hRet_U l hy).1.1.1.2 (mem_iUnion.mpr ⟨i, hi⟩),
      fun i => disjoint_left.mpr fun _ hy hi => (hRet_U l hy).1.1.2 (mem_iUnion.mpr ⟨i, hi⟩),
      fun i hne => disjoint_left.mpr fun _ hy hi => (hRet_U l hy).1.2 (mem_iUnion.mpr ⟨⟨i, hne⟩, hi⟩),
      fun i hi _ hy => mem_iInter.mp (hRet_U l hy).2 ⟨i, hi⟩⟩,
    fun l u hu v hvlo hvhi => hCyl_spec l u hu v hvlo
      (hvhi.trans (mul_le_mul_of_nonneg_right (by linarith [min_le_right (ε_ret l) (ε_cyl l)]) (S1.ρ l).2.1.le))⟩

end Step0EnvA

#print axioms Poincare4DModern.Core.sw99BS0_mkShear
#print axioms Poincare4DModern.Core.sw99BS0_shearBump_top
#print axioms Poincare4DModern.Core.sw99BS0_exists_dThin
#print axioms Poincare4DModern.Core.sw99BS0_retAndRim_setup

end Poincare4DModern.Core
