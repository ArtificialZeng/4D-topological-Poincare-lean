/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_ConcreteOutgoingTubeC_4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Group C (`SwFinal_InstC`, Part C2A): Pre-`99B` Step 3 Geometry & Shell Helpers
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_ConcreteOutgoingTubeC2A_4D`)

Strictly `≤ 30 KB`, zero `SwFinal_99B` imports:
- `swFinalInstC_shearBump_eq_zero`: `swP1MidJ_02D1_shearBump = 0` on `[0, R_sync]`.
- `swFinalInstC_norm_tgReflX2D` / `swFinalInstC_norm_tgReflY2D`: isometry of `tgReflX2D` / `tgReflY2D`.
- `swFinalInstC_4zone_sub_Kslot`: all 4 straightened outgoing zones land in `K_out_slot i`.
- `swFinalInstC_cyl_ballFar`: clamped `swFinalInstCross_cyl` maps into `ball (x₀, 0) δ_far` inside `D² × D²`.
- `swFinalInstC_shell_sub_Kslot_Uslot_thinD`: pole collar shell `K_cyl i` lands in `K_out_slot i`,
  `swFinalRoom01_U_slot_req i`, and avoids every `swFinalThinDonor R j`.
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

open private swInstCross_norm_sub_z0 from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstCross_ConcreteCrossPack4D

section C2AHelpers

lemma swFinalInstC_shearBump_eq_zero {R_sync R_mid s : ℝ}
    (hRs0 : 0 < R_sync) (hRsm : R_sync < R_mid) (hs0 : 0 ≤ s) (hs_le : s ≤ R_sync) :
    swP1MidJ_02D1_shearBump R_sync R_mid s = 0 := by
  unfold swP1MidJ_02D1_shearBump
  apply Real.smoothTransition.zero_of_nonpos
  have hR0 : R_sync < R_sync + (R_mid - R_sync) / 4 := by linarith
  have hR1 : R_sync + (R_mid - R_sync) / 4 < R_sync + 3 * (R_mid - R_sync) / 4 := by linarith
  have hnum : s ^ 2 - (R_sync + (R_mid - R_sync) / 4) ^ 2 ≤ 0 := by nlinarith
  have hden : 0 < (R_sync + 3 * (R_mid - R_sync) / 4) ^ 2 - (R_sync + (R_mid - R_sync) / 4) ^ 2 := by nlinarith
  exact div_nonpos_of_nonpos_of_nonneg hnum hden.le

lemma swFinalInstC_norm_tgReflX2D (b : Bool) (x : Euc 2) : ‖tgReflX2D b x‖ = ‖x‖ := by
  have hsq : ‖tgReflX2D b x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    cases b <;> simp [tgReflX2D, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (tgReflX2D b x), norm_nonneg x]

lemma swFinalInstC_norm_tgReflY2D (b : Bool) (x : Euc 2) : ‖tgReflY2D b x‖ = ‖x‖ := by
  have hsq : ‖tgReflY2D b x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    cases b <;> simp [tgReflY2D, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (tgReflY2D b x), norm_nonneg x]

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

/-- All 4 zones of a straightened outgoing annulus land in `K_out_slot i`. -/
theorem swFinalInstC_4zone_sub_Kslot
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif)
    (i : J_don) {x₀ : ClosedD2} {δ₀ δ_W δ_far ε_post ρ_w ρ_cap d_thin r_exp : ℝ}
    {Φ : SmoothEucDiffeo 4} {φ_str : ℝ → Euc 2 → Euc 2} {K_slot : Set M} {A_out₀ : Cdx25B2RegularAnnulus M}
    (hρw_cap : ρ_w ≤ ρ_cap) (hd1 : d_thin ≤ 1) (hre_lt : r_exp < 1 / 4)
    (hΦ_snd : ∀ z : Euc4, (e2p (Φ.toEquiv z)).2 = (e2p z).2)
    (hRet_sub : swFinalOutEnv_retCyl Qv (swInstC_base (Sel := Sel) i) x₀ (2 * δ₀) (S1.ρ (swInstC_base (Sel := Sel) i)).1 ⊆
      S1.B.swarmRetainedBase S1.ρ (swInstC_base (Sel := Sel) i))
    (hRetCyl_mid : ∀ z ∈ Metric.ball (p2e (x₀.1, 0)) δ_W,
      (1 + ε_post) * (S1.ρ (swInstC_base (Sel := Sel) i)).1 < ‖(e2p z).2‖ →
        (Qv.Q.S.whitney (swInstC_base (Sel := Sel) i)).extMap z ∉
          swFinalOutEnv_retCyl Qv (swInstC_base (Sel := Sel) i) x₀ (2 * δ₀) ((1 + ε_post) * (S1.ρ (swInstC_base (Sel := Sel) i)).1))
    (hCyl_res : ∀ u' ∈ Metric.closedBall x₀.1 (2 * δ₀), ∀ v : Euc 2,
      (S1.ρ (swInstC_base (Sel := Sel) i)).1 < ‖v‖ → ‖v‖ ≤ (1 + ε_post) * (S1.ρ (swInstC_base (Sel := Sel) i)).1 →
      (Qv.Q.S.whitney (swInstC_base (Sel := Sel) i)).extMap (p2e (u', v)) ∉
        swGroupCReserveCollar ((R i.1).torus i.2) (r_res (swInstC_base (Sel := Sel) i)))
    (hKslot_contains : let l := swInstC_base (Sel := Sel) i
      let H_don := (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap
      (((Qv.Q.S.whitney l).extMap ∘ Φ.toEquiv) ''
        {z : Euc4 | ‖(e2p z).2‖ ≤ (1 + ε_post) * (S1.ρ l).1 ∧
          ‖(e2p z).1 - ((swFinal03_z_p R i).1 +
            swP1MidJ_02D1_shearBump ((1 + ε_post / 2) * (S1.ρ l).1) ((1 + ε_post) * (S1.ρ l).1) ‖(e2p z).2‖ •
              φ_str ((R i.1).num.offset i.2) (e2p z).2)‖ ≤ 2 * ρ_cap}) ∪
      (H_don '' {w : Euc4 | ‖(e2p w).1‖ ≤ 1 / 4 ∧ ‖(e2p w).2‖ ≤ d_thin} \
        swFinalOutEnv_retCyl Qv l x₀ (2 * δ₀) ((1 + ε_post) * (S1.ρ l).1)) ∪
      swGroupCReserveCollar ((R i.1).torus i.2) r_exp ∪ swFinalThinDonor R i ⊆ K_slot)
    (h4z : ∀ y ∈ A_out₀.F '' cdx25B_annulus,
      let l := swInstC_base (Sel := Sel) i; let W_str := (Qv.Q.S.whitney l).extMap ∘ Φ.toEquiv
      let H_don := (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap
      (∃ u' v : Euc 2, Φ.toEquiv (p2e ((swFinal03_z_p R i).1 + u', v)) ∈ Metric.ball (p2e (x₀.1, 0)) δ_far ∧
        (S1.ρ l).1 < ‖v‖ ∧ ‖v‖ ≤ (1 + ε_post) * (S1.ρ l).1 ∧
        ‖u' - swP1MidJ_02D1_shearBump ((1 + ε_post / 2) * (S1.ρ l).1) ((1 + ε_post) * (S1.ρ l).1) ‖v‖ •
          φ_str ((R i.1).num.offset i.2) v‖ ≤ 2 * ρ_w ∧
        y = W_str (p2e ((swFinal03_z_p R i).1 + u', v)) ∧ y ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l) ∨
      ((∃ u' v : Euc 2, Φ.toEquiv (p2e (u', v)) ∈ Metric.ball (p2e (x₀.1, 0)) δ_W ∧
        (1 + ε_post) * (S1.ρ l).1 < ‖v‖ ∧ y = W_str (p2e (u', v))) ∧
        y ∈ H_don '' {w : Euc4 | ‖(e2p w).1‖ < 1 / 4 ∧ ‖(e2p w).2‖ < d_thin}) ∨
      y ∈ H_don '' {w : Euc4 | r_res l ≤ ‖(e2p w).1‖ ∧ ‖(e2p w).1‖ ≤ r_exp ∧ ‖(e2p w).2‖ < d_thin} ∨
      y ∈ H_don '' {w : Euc4 | r_exp ≤ ‖(e2p w).1‖ ∧ ‖(e2p w).1‖ ≤ 1 / 4 ∧ ‖(e2p w).2‖ ≤ 1}) :
    A_out₀.F '' cdx25B_annulus ⊆ K_slot := fun y hy => by
  let l := swInstC_base (Sel := Sel) i
  rcases h4z y hy with ⟨u', v, _, _, hv_le, hsh, rfl, _⟩ | ⟨⟨u', v, hball, hv_gt, hy_eq⟩, hDT⟩ | hFar | hRim
  · apply hKslot_contains; left; left; left
    refine ⟨p2e ((swFinal03_z_p R i).1 + u', v), ⟨by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hv_le, ?_⟩, rfl⟩
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hrew : (swFinal03_z_p R i).1 + u' - ((swFinal03_z_p R i).1 +
        swP1MidJ_02D1_shearBump ((1 + ε_post / 2) * (S1.ρ l).1) ((1 + ε_post) * (S1.ρ l).1) ‖v‖ •
          φ_str ((R i.1).num.offset i.2) v) =
        u' - swP1MidJ_02D1_shearBump ((1 + ε_post / 2) * (S1.ρ l).1) ((1 + ε_post) * (S1.ρ l).1) ‖v‖ •
          φ_str ((R i.1).num.offset i.2) v := by abel
    rw [hrew]; exact hsh.trans (by linarith)
  · apply hKslot_contains; left; left; right
    refine ⟨by rcases hDT with ⟨w, ⟨hw1, hw2⟩, hw_eq⟩; exact ⟨w, ⟨hw1.le, hw2.le⟩, hw_eq⟩, fun hCyl => ?_⟩
    rw [hy_eq] at hCyl
    exact hRetCyl_mid (Φ.toEquiv (p2e (u', v))) hball (by rw [hΦ_snd, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv_gt) hCyl
  · apply hKslot_contains; left; left; right
    have hRes : y ∈ swGroupCReserveCollar ((R i.1).torus i.2) (r_res l) := by
      rcases hFar with ⟨w, hw, rfl⟩; exact ⟨w, ⟨hw.1, hw.2.1.trans hre_lt.le, hw.2.2.le.trans hd1⟩, rfl⟩
    refine ⟨by rcases hFar with ⟨w, hw, rfl⟩; exact ⟨w, ⟨hw.2.1.trans hre_lt.le, hw.2.2.le⟩, rfl⟩, fun hCyl => ?_⟩
    rcases hCyl with ⟨z₂, ⟨hz2u, hz2v⟩, hEq2⟩
    by_cases hv2 : ‖(e2p z₂).2‖ ≤ (S1.ρ l).1
    · exact Set.disjoint_left.mp (hGood.h04A.hRet l) (hRet_sub ⟨z₂, ⟨hz2u, hv2⟩, hEq2⟩) (swInstC_resCollar_sub_Zres hGood i le_rfl hRes)
    · have h2 := hCyl_res (e2p z₂).1 (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hz2u) (e2p z₂).2 (not_le.mp hv2) hz2v
      rw [euc2ProdToEuc4_euc4ToEuc2Prod, hEq2] at h2; exact h2 hRes
  · apply hKslot_contains; left; right; exact hRim

/-- Clamped open cylinder maps into `ball (x₀, 0) δ_far` inside `D² × D²`. -/
theorem swFinalInstC_cyl_ballFar
    (l : Qv.Q.S.κ) {x₀ z_p : ClosedD2} {δ₀ δ_far ε_post ρ_cap r_u_c R_max_c : ℝ}
    {a_k : Euc 2 → Euc 2} {Φ : SmoothEucDiffeo 4}
    (hε0 : 0 < ε_post) (hδfar_le : δ_far ≤ δ₀) (hband : ‖x₀.1‖ + 4 * δ₀ < Qv.Q.bandStart l)
    (hRmid_le1 : (1 + ε_post) * (S1.ρ l).1 ≤ 1) (hRmid_far : (1 + ε_post) * (S1.ρ l).1 < δ_far / 4)
    (hzp_near : ‖z_p.1 - x₀.1‖ < δ_far / 4) (hρcap_le : ρ_cap ≤ δ_far / 16)
    (hruc_le : r_u_c ≤ (3 / 2 : ℝ) * ρ_cap) (hRmc_lt : R_max_c < (1 + ε_post / 2) * (S1.ρ l).1)
    (hak : ∀ v : Euc 2, ‖v‖ ≤ (1 + ε_post) * (S1.ρ l).1 → ‖a_k v - x₀.1‖ ≤ δ_far / 8)
    (hΦ_loc : ∀ u' v : Euc 2, ‖u' - x₀.1‖ ≤ δ₀ → ‖v‖ ≤ (1 + ε_post) * (S1.ρ l).1 →
      Φ.toEquiv (p2e (u', v)) = p2e (u' + (a_k v - x₀.1), v)) :
    ∀ z ∈ swFinalInstCross_cyl z_p.1 r_u_c R_max_c,
      Φ.toEquiv z ∈ Metric.ball (p2e (x₀.1, 0)) δ_far ∧
      ‖(e2p (Φ.toEquiv z)).1‖ ≤ 1 ∧ ‖(e2p (Φ.toEquiv z)).2‖ ≤ 1 := fun z hz => by
  have hρ0 := (S1.ρ l).2.1
  have hzu_near : ‖(e2p z).1 - x₀.1‖ < (11 / 32 : ℝ) * δ_far := by
    have h1 := norm_add_le ((e2p z).1 - z_p.1) (z_p.1 - x₀.1)
    rw [sub_add_sub_cancel] at h1; linarith [hz.1]
  have hzu_δ₀ : ‖(e2p z).1 - x₀.1‖ ≤ δ₀ := by linarith [hz.1, norm_nonneg ((e2p z).1 - z_p.1)]
  have hzv_mid : ‖(e2p z).2‖ ≤ (1 + ε_post) * (S1.ρ l).1 := by
    have hlt := hz.2.trans hRmc_lt; nlinarith
  have hΦz : Φ.toEquiv z = p2e ((e2p z).1 + (a_k (e2p z).2 - x₀.1), (e2p z).2) :=
    (congrArg Φ.toEquiv (euc2ProdToEuc4_euc4ToEuc2Prod z).symm).trans (hΦ_loc (e2p z).1 (e2p z).2 hzu_δ₀ hzv_mid)
  have hfst : ‖(e2p (Φ.toEquiv z)).1 - x₀.1‖ < (15 / 32 : ℝ) * δ_far := by
    rw [hΦz, euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 := norm_add_le ((e2p z).1 - x₀.1) (a_k (e2p z).2 - x₀.1)
    rw [show (e2p z).1 - x₀.1 + (a_k (e2p z).2 - x₀.1) = (e2p z).1 + (a_k (e2p z).2 - x₀.1) - x₀.1 by abel] at h2
    linarith [hak (e2p z).2 hzv_mid]
  have hsnd : ‖(e2p (Φ.toEquiv z)).2‖ < δ_far / 4 := by
    rw [hΦz, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
  have hδf0 : 0 < δ_far := by linarith [norm_nonneg (z_p.1 - x₀.1), hzp_near]
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]; linarith [swInstCross_norm_sub_z0 x₀.1 (Φ.toEquiv z)]
  · have htri := norm_add_le ((e2p (Φ.toEquiv z)).1 - x₀.1) x₀.1
    rw [sub_add_cancel] at htri; linarith [Qv.Q.bandStart_lt_half l]
  · rw [hΦz, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hzv_mid.trans hRmid_le1

/-- Pole-collar shell `K_cyl i` lies inside `K_out_slot i` and `swFinalRoom01_U_slot_req i`, and
is disjoint from every `swFinalThinDonor R j`. -/
theorem swFinalInstC_shell_sub_Kslot_Uslot_thinD
    (i : J_don) {x₀ : ClosedD2} {δ₀ δ_far ε_post ρ_graph ρ_0 ρ_cap R_0 R_hi d_thin r_exp : ℝ}
    {a_k : Euc 2 → Euc 2} {Φ : SmoothEucDiffeo 4} {φ_str : ℝ → Euc 2 → Euc 2} {K_slot : Set M}
    (hε0 : 0 < ε_post) (hδfar_le : δ_far ≤ δ₀)
    (hband : ‖x₀.1‖ + 4 * δ₀ < Qv.Q.bandStart (swInstC_base (Sel := Sel) i))
    (hRmid_ρg : (1 + ε_post) * (S1.ρ (swInstC_base (Sel := Sel) i)).1 ≤ ρ_graph)
    (hzp_near : ‖(swFinal03_z_p R i).1 - x₀.1‖ < δ_far / 4)
    (hρcap0 : 0 < ρ_cap) (hρcap_le : ρ_cap ≤ δ_far / 16) (h2cap_lt : 2 * ρ_cap < ‖(swFinal03_z_p R i).1 - x₀.1‖)
    (hρ0_cap : ρ_0 ≤ ρ_cap) (hR0_gt1 : 1 < R_0) (hRhi_lt : R_hi < 1 + ε_post / 2)
    (hak : ∀ v : Euc 2, ‖v‖ ≤ (1 + ε_post) * (S1.ρ (swInstC_base (Sel := Sel) i)).1 → ‖a_k v - x₀.1‖ ≤ δ₀ / 4)
    (hGraph : ∀ u' v : Euc 2, ‖u'‖ ≤ 1 → ‖v‖ ≤ ρ_graph →
      ((Qv.Q.S.whitney (swInstC_base (Sel := Sel) i)).extMap (p2e (u', v)) ∈
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv (swInstC_base (Sel := Sel) i) ↔ u' = a_k v))
    (hΦ_loc : ∀ u' v : Euc 2, ‖u' - x₀.1‖ ≤ δ₀ → ‖v‖ ≤ (1 + ε_post) * (S1.ρ (swInstC_base (Sel := Sel) i)).1 →
      Φ.toEquiv (p2e (u', v)) = p2e (u' + (a_k v - x₀.1), v))
    (hKslot_contains : let l := swInstC_base (Sel := Sel) i
      let H_don := (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap
      (((Qv.Q.S.whitney l).extMap ∘ Φ.toEquiv) ''
        {z : Euc4 | ‖(e2p z).2‖ ≤ (1 + ε_post) * (S1.ρ l).1 ∧
          ‖(e2p z).1 - ((swFinal03_z_p R i).1 +
            swP1MidJ_02D1_shearBump ((1 + ε_post / 2) * (S1.ρ l).1) ((1 + ε_post) * (S1.ρ l).1) ‖(e2p z).2‖ •
              φ_str ((R i.1).num.offset i.2) (e2p z).2)‖ ≤ 2 * ρ_cap}) ∪
      (H_don '' {w : Euc4 | ‖(e2p w).1‖ ≤ 1 / 4 ∧ ‖(e2p w).2‖ ≤ d_thin} \
        swFinalOutEnv_retCyl Qv l x₀ (2 * δ₀) ((1 + ε_post) * (S1.ρ l).1)) ∪
      swGroupCReserveCollar ((R i.1).torus i.2) r_exp ∪ swFinalThinDonor R i ⊆ K_slot)
    (hCyl_clear : let l := swInstC_base (Sel := Sel) i
      ∀ u' ∈ Metric.closedBall x₀.1 (2 * δ₀), ∀ v : Euc 2,
        (S1.ρ l).1 < ‖v‖ → ‖v‖ ≤ (1 + ε_post) * (S1.ρ l).1 →
        let y := (Qv.Q.S.whitney l).extMap (p2e (u', v))
        y ∈ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i) ∧ y ∉ swFinalTopAll CA_ext CB_ext ∧
        y ∉ (⋃ x : I_par, Set.range (G.C x).disc.core) ∧ (∀ j : J_don, y ∉ swFinalThinDonor R j) ∧
        (y ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l → ∀ x : I_par, y ∉ swFinalSlotObs sep x)) :
    let l := swInstC_base (Sel := Sel) i
    let S_sh := ((Qv.Q.S.whitney l).extMap ∘ Φ.toEquiv) ''
      {z : Euc4 | ‖(e2p z).1 - (swFinal03_z_p R i).1‖ ≤ ρ_0 ∧
        R_0 * (S1.ρ l).1 ≤ ‖(e2p z).2‖ ∧ ‖(e2p z).2‖ ≤ R_hi * (S1.ρ l).1}
    S_sh ⊆ K_slot ∧ S_sh ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i ∧
      ∀ j : J_don, Disjoint S_sh (swFinalThinDonor R j) := by
  intro l S_sh; have hρ0 := (S1.ρ l).2.1
  have hpt : ∀ z : Euc4, ‖(e2p z).1 - (swFinal03_z_p R i).1‖ ≤ ρ_0 →
      R_0 * (S1.ρ l).1 ≤ ‖(e2p z).2‖ → ‖(e2p z).2‖ ≤ R_hi * (S1.ρ l).1 →
      let y := ((Qv.Q.S.whitney l).extMap ∘ Φ.toEquiv) z
      y ∈ K_slot ∧ y ∈ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i ∧ ∀ j, y ∉ swFinalThinDonor R j := by
    intro z hzu hzv_lo hzv_hi
    have hzv_sync : ‖(e2p z).2‖ ≤ (1 + ε_post / 2) * (S1.ρ l).1 := hzv_hi.trans (mul_le_mul_of_nonneg_right hRhi_lt.le hρ0.le)
    have hzv_mid : ‖(e2p z).2‖ ≤ (1 + ε_post) * (S1.ρ l).1 := by nlinarith
    have hσ0 : swP1MidJ_02D1_shearBump ((1 + ε_post / 2) * (S1.ρ l).1) ((1 + ε_post) * (S1.ρ l).1) ‖(e2p z).2‖ = 0 :=
      swFinalInstC_shearBump_eq_zero (by nlinarith) (by nlinarith) (norm_nonneg _) hzv_sync
    have hK : ((Qv.Q.S.whitney l).extMap ∘ Φ.toEquiv) z ∈ K_slot := by
      apply hKslot_contains; left; left; left
      refine ⟨z, ⟨hzv_mid, ?_⟩, rfl⟩
      rw [hσ0, zero_smul, add_zero]; linarith
    have hzu_δ₀ : ‖(e2p z).1 - x₀.1‖ ≤ δ₀ := by
      have h1 := norm_add_le ((e2p z).1 - (swFinal03_z_p R i).1) ((swFinal03_z_p R i).1 - x₀.1)
      rw [sub_add_sub_cancel] at h1; linarith
    have hΦz : Φ.toEquiv z = p2e ((e2p z).1 + (a_k (e2p z).2 - x₀.1), (e2p z).2) :=
      (congrArg Φ.toEquiv (euc2ProdToEuc4_euc4ToEuc2Prod z).symm).trans (hΦ_loc (e2p z).1 (e2p z).2 hzu_δ₀ hzv_mid)
    set u' := (e2p z).1 + (a_k (e2p z).2 - x₀.1); set v := (e2p z).2
    have hu'_2δ : ‖u' - x₀.1‖ ≤ 2 * δ₀ := by
      have h1 := norm_add_le ((e2p z).1 - x₀.1) (a_k v - x₀.1)
      rw [show (e2p z).1 - x₀.1 + (a_k v - x₀.1) = u' - x₀.1 by dsimp only [u']; abel] at h1
      linarith [hak v hzv_mid]
    have hy_eq : ((Qv.Q.S.whitney l).extMap ∘ Φ.toEquiv) z = (Qv.Q.S.whitney l).extMap (p2e (u', v)) := by
      change (Qv.Q.S.whitney l).extMap (Φ.toEquiv z) = _; rw [hΦz]
    have hcc := hCyl_clear u' (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hu'_2δ) v (by nlinarith) hzv_mid
    have hu'_le1 : ‖u'‖ ≤ 1 := by
      have htri := norm_add_le (u' - x₀.1) x₀.1; rw [sub_add_cancel] at htri
      linarith [Qv.Q.bandStart_lt_half l]
    have hno_neck : (Qv.Q.S.whitney l).extMap (p2e (u', v)) ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l := by
      rw [hGraph u' v hu'_le1 (hzv_mid.trans hRmid_ρg)]
      intro hEq
      have h1 : (e2p z).1 - x₀.1 + a_k v = 0 + a_k v := by rw [zero_add]; convert hEq using 1; dsimp only [u']; abel
      have hz1_eq : (e2p z).1 = x₀.1 := sub_eq_zero.mp (add_right_cancel h1)
      rw [hz1_eq, norm_sub_rev] at hzu; linarith
    refine ⟨hK, ?_, by rw [hy_eq]; exact hcc.2.2.2.1⟩
    rw [hy_eq]; refine ⟨⟨⟨hcc.1, hcc.2.2.2.2 hno_neck _⟩, ?_⟩, hcc.2.1⟩
    intro hZ; rcases Set.mem_iUnion.mp hZ with ⟨x, hx⟩; exact hcc.2.2.1 (Set.mem_iUnion.mpr ⟨x.1, hx⟩)
  refine ⟨fun _ hy => by rcases hy with ⟨z, ⟨h1, h2, h3⟩, rfl⟩; exact (hpt z h1 h2 h3).1,
    fun _ hy => by rcases hy with ⟨z, ⟨h1, h2, h3⟩, rfl⟩; exact (hpt z h1 h2 h3).2.1,
    fun j => Set.disjoint_left.mpr fun _ hy hj => by rcases hy with ⟨z, ⟨h1, h2, h3⟩, rfl⟩; exact (hpt z h1 h2 h3).2.2 j hj⟩

/-- Same-base `c_z` pole-separation helper avoiding dependent `subst` on `swInstC_base`. -/
lemma swFinalInstC_cz_sep_sameBase
    {α_cut c_z : Qv.Q.S.κ → ℝ}
    (hcz_sep : ∀ l (α₁ α₂ : ℝ), 0 < α₁ → α₁ < α_cut l → 0 < α₂ → α₂ < α_cut l →
      ∀ (h1 : |α₁| ≤ 1 / 16) (h2 : |α₂| ≤ 1 / 16) {w₁ w₂ : ℝ} (hw10 : 0 < w₁) (hw1 : w₁ ≤ 1 / 32)
        (hw20 : 0 < w₂) (hw2 : w₂ ≤ 1 / 32)
        (T₁ : SwarmV5.SwarmLiftedParallelTorus Qv l false α₁ w₁ h1 hw10 hw1)
        (T₂ : SwarmV5.SwarmLiftedParallelTorus Qv l false α₂ w₂ h2 hw20 hw2) (z₁ z₂ : ClosedD2),
        (Qv.Q.S.whitney l).core z₁ = T₁.torusMap (torusChordMap 0) →
        (Qv.Q.S.whitney l).core z₂ = T₂.torusMap (torusChordMap 0) → c_z l * |α₁ - α₂| ≤ ‖z₁.1 - z₂.1‖)
    {i j : J_don} (hαi : (R i.1).num.offset i.2 < α_cut (swInstC_base (Sel := Sel) i))
    (hαj : (R j.1).num.offset j.2 < α_cut (swInstC_base (Sel := Sel) j))
    (hij : swInstC_base (Sel := Sel) i = swInstC_base (Sel := Sel) j) :
    c_z (swInstC_base (Sel := Sel) i) * |(R i.1).num.offset i.2 - (R j.1).num.offset j.2| ≤
      ‖(swFinal03_z_p R i).1 - (swFinal03_z_p R j).1‖ := by
  have hi_p := (swFinal03_z_p_props R i).2.2.2.1
  have hj_p := (swFinal03_z_p_props R j).2.2.2.1
  generalize hli : swInstC_base (Sel := Sel) i = li at hij hαi hi_p ⊢
  generalize hlj : swInstC_base (Sel := Sel) j = lj at hij hαj hj_p
  subst hij
  exact hcz_sep li _ _ ((R i.1).num.offset_pos i.2) hαi ((R j.1).num.offset_pos j.2) hαj
    ((R i.1).num.offset_bd i.2) ((R j.1).num.offset_bd j.2)
    ((R i.1).num.width_pos i.2) ((R i.1).num.width_bd i.2)
    ((R j.1).num.width_pos j.2) ((R j.1).num.width_bd j.2)
    (hli ▸ (R i.1).torus i.2) (hlj ▸ (R j.1).torus j.2)
    (swFinal03_z_p R i) (swFinal03_z_p R j)
    (by subst hli; exact hi_p) (by subst hlj; exact hj_p)

end C2AHelpers

#print axioms Poincare4DModern.Core.swFinalInstC_shearBump_eq_zero
#print axioms Poincare4DModern.Core.swFinalInstC_norm_tgReflX2D
#print axioms Poincare4DModern.Core.swFinalInstC_norm_tgReflY2D
#print axioms Poincare4DModern.Core.swFinalInstC_4zone_sub_Kslot
#print axioms Poincare4DModern.Core.swFinalInstC_cyl_ballFar
#print axioms Poincare4DModern.Core.swFinalInstC_shell_sub_Kslot_Uslot_thinD
#print axioms Poincare4DModern.Core.swFinalInstC_cz_sep_sameBase

end Poincare4DModern.Core
