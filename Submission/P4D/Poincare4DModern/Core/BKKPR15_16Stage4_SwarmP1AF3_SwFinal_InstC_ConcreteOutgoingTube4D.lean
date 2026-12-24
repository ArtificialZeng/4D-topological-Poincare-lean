/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_ConcreteOutgoingTubeB_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Group C (`SwFinal_InstC`): 4-Zone → `hOut_sub` + 9-Field `SwFinalInstCPack` + `SwFinal_OutEnv`
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_ConcreteOutgoingTube4D`)

Strictly `≤ 30 KB` main Group C outgoing-tube closer (imports Parts A & B `≤ 30 KB` each):
- Re-exports `swFinalInstC_exists_pureQv_retBaseGuard`, `swFinalInstC_cylClear_epsPost`,
  and `swFinalInstC_delayedRim_clear_slotObs`.
- `swFinalInstC_instCPack_and_hOutSub_of_4zone`: closes `hOut_sub`, all 9 fields of
  `SwFinal_98.SwFinalInstCPack`, and `SwFinal_OutEnv` 3-piece containment for any straightened
  4-zone outgoing family matching `SwFinal_InstC_01`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Master4ZoneCloser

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

/-- **Master 4-Zone → `hOut_sub` + 9-Field `SwFinalInstCPack` + `SwFinal_OutEnv` Closer** (1:1 aligned to `SwFinal_InstC_01`). -/
theorem swFinalInstC_instCPack_and_hOutSub_of_4zone
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif)
    (x₀ : Qv.Q.S.κ → ClosedD2) (δ₀ δ_W δ_far ε_post R_mid c_z L_αv : Qv.Q.S.κ → ℝ)
    (Φ : Qv.Q.S.κ → SmoothEucDiffeo 4) (φ_str : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2) (σ : Qv.Q.S.κ → ℝ → ℝ)
    (hcz0 : ∀ l, 0 < c_z l) (hL0 : ∀ l, 0 ≤ L_αv l)
    (hδ_le : ∀ l, δ_far l ≤ δ_W l ∧ δ_W l ≤ 2 * δ₀ l)
    (hΦ_snd : ∀ l (z : Euc4), (euc4ToEuc2Prod ((Φ l).toEquiv z)).2 = (euc4ToEuc2Prod z).2)
    (hInjW : ∀ l, Set.InjOn (Qv.Q.S.whitney l).extMap (Metric.ball (euc2ProdToEuc4 ((x₀ l).1, 0)) (δ_W l)))
    (hRmid_bd : ∀ l, (S1.ρ l).1 < R_mid l ∧ R_mid l ≤ (1 + ε_post l) * (S1.ρ l).1 ∧ R_mid l ≤ 1)
    (hLR : ∀ l, L_αv l * R_mid l < c_z l / 4) (hσ : ∀ l t, 0 ≤ σ l t ∧ σ l t ≤ 1)
    (hφ_lip : ∀ l (i j : J_don) (v : Euc 2), swInstC_base (Sel := Sel) i = l → swInstC_base (Sel := Sel) j = l → ‖v‖ ≤ 1 →
      ‖φ_str l ((R i.1).num.offset i.2) v - φ_str l ((R j.1).num.offset j.2) v‖ ≤
        L_αv l * |(R i.1).num.offset i.2 - (R j.1).num.offset j.2| * ‖v‖)
    (hRetGuard : ∀ l (z : Euc4), z ∈ Metric.ball (euc2ProdToEuc4 ((x₀ l).1, 0)) (δ_W l) →
      (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ → (Qv.Q.S.whitney l).extMap z ∉ S1.B.swarmRetainedBase S1.ρ l)
    (hCyl_clear : ∀ l, ∀ u ∈ Metric.closedBall (x₀ l).1 (2 * δ₀ l), ∀ v : Euc 2,
      (S1.ρ l).1 < ‖v‖ → ‖v‖ ≤ (1 + ε_post l) * (S1.ρ l).1 →
      let y := (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, v))
      y ∈ interior (S1.B.N l) ∧ (∀ i : J_don, swInstC_base (Sel := Sel) i = l → y ∈ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i)) ∧
      y ∉ swFinalTopAll CA_ext CB_ext ∧ y ∉ (⋃ x : I_par, Set.range (G.C x).disc.core) ∧
      (∀ j : J_don, y ∉ swFinalThinDonor R j) ∧ (∀ j : J_don, swInstC_base (Sel := Sel) j ≠ l → y ∉ swFinalE1FullDonor R j) ∧
      (∀ j : J_don, swInstC_base (Sel := Sel) j = l → y ∉ swGroupCReserveCollar ((R j.1).torus j.2) (r_res l)) ∧
      (y ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l → ∀ x : I_par, y ∉ swFinalSlotObs sep x))
    (z_p : J_don → ClosedD2) (ρ_w d_thin r_exp : J_don → ℝ) (b_q b_w : J_don → Bool) (A_out : J_don → Cdx25B2RegularAnnulus M)
    (hSep_ij : ∀ i j : J_don, swInstC_base (Sel := Sel) i = swInstC_base (Sel := Sel) j →
      c_z (swInstC_base (Sel := Sel) i) * |(R i.1).num.offset i.2 - (R j.1).num.offset j.2| ≤ ‖(z_p i).1 - (z_p j).1‖)
    (hρw_ij : ∀ i j : J_don, i ≠ j → swInstC_base (Sel := Sel) i = swInstC_base (Sel := Sel) j →
      2 * ρ_w i + 2 * ρ_w j < (c_z (swInstC_base (Sel := Sel) i) / 2) * |(R i.1).num.offset i.2 - (R j.1).num.offset j.2|)
    (hd_props : ∀ i : J_don, 0 < d_thin i ∧ d_thin i ≤ 1 / 2 ∧ d_thin i / 2 < b_clif (swInstC_base (Sel := Sel) i))
    (hr_props : ∀ i : J_don, r_res (swInstC_base (Sel := Sel) i) ≤ r_exp i ∧ r_exp i < 1 / 4 ∧
      ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g),
        Disjoint (swGroupCReserveCollar ((R i.1).torus i.2) (r_exp i)) ((S1.t k).torusMap j '' modelPuncturedTorus4D))
    (hRim_out : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
      (A_out (swFinalGroupF_slot Sel x j)).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((((R (swFinalGroupF_slot Sel x j).1).torus (swFinalGroupF_slot Sel x j).2).torusMap ∘
          torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q (swFinalGroupF_slot Sel x j)) q.1.1.1,
            tgReflX2D (b_w (swFinalGroupF_slot Sel x j)) q.1.2.1)))
    (hOut_ownD : ∀ i : J_don, Disjoint ((A_out i).F '' cdx25B_openAnnulus) (swFinalThinDonor R i))
    (h4zone : ∀ i : J_don, ∀ y ∈ (A_out i).F '' cdx25B_annulus,
      let l := swInstC_base (Sel := Sel) i; let W_str := (Qv.Q.S.whitney l).extMap ∘ (Φ l).toEquiv
      let H_don := (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap
      (∃ u' v : Euc 2, (Φ l).toEquiv (euc2ProdToEuc4 ((z_p i).1 + u', v)) ∈ Metric.ball (euc2ProdToEuc4 ((x₀ l).1, 0)) (δ_far l) ∧
        (S1.ρ l).1 < ‖v‖ ∧ ‖v‖ ≤ R_mid l ∧ ‖u' - σ l ‖v‖ • φ_str l ((R i.1).num.offset i.2) v‖ ≤ 2 * ρ_w i ∧
        y = W_str (euc2ProdToEuc4 ((z_p i).1 + u', v)) ∧ y ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l) ∨
      ((∃ u' v : Euc 2, (Φ l).toEquiv (euc2ProdToEuc4 (u', v)) ∈ Metric.ball (euc2ProdToEuc4 ((x₀ l).1, 0)) (δ_W l) ∧
        R_mid l < ‖v‖ ∧ y = W_str (euc2ProdToEuc4 (u', v))) ∧
        y ∈ H_don '' {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ < d_thin i}) ∨
      y ∈ H_don '' {w : Euc4 | r_res l ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ r_exp i ∧ ‖(euc4ToEuc2Prod w).2‖ < d_thin i} ∨
      y ∈ H_don '' {w : Euc4 | r_exp i ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1}) :
    (∀ i : J_don, (A_out i).F '' cdx25B_annulus ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i) ∧
    SwFinalInstCPack sep Sel R CA_ext CB_ext b_q b_w A_out ∧
    (∀ i : J_don, let l := swInstC_base (Sel := Sel) i
      let H_don := (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap
      (A_out i).F '' cdx25B_annulus ⊆
        swFinalOutEnv_retCyl Qv l (x₀ l) (2 * δ₀ l) ((1 + ε_post l) * (S1.ρ l).1) ∪
        H_don '' {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ d_thin i} ∪
        H_don '' {w : Euc4 | r_exp i ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1}) := by
  have hInfo (i : J_don) := swFinal_groupC_halfPuncBox_and_thinBox_clear_all hFull hGood.h04A
    hGood.hThinFull_clear_s1NoBase hGood.hForRet_clear_car hGood.hTop_clear_puncBox i
  have hHalf_N (i : J_don) : swGroupCHalfPuncBox ((R i.1).torus i.2) ⊆ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i) :=
    ((hInfo i).1.trans ((swFinalC1_puncBox_sub_cornerOpenBall_and_clears hFull hGood.h04A hGood.hTop_clear_puncBox).2.2.2.2.2.1 i)).trans
      ((Qv.Q.cornerChart (swInstC_base (Sel := Sel) i)).chart.imgOpenBall_subset_imgBall.trans (swFinalRoom01_cornerBall_sub_ownerN_br Sel R i))
  have hΦ_ball_u (l : Qv.Q.S.κ) {z : Euc4} (hz : (Φ l).toEquiv z ∈ Metric.ball (euc2ProdToEuc4 ((x₀ l).1, 0)) (δ_far l)) :
      let u := (euc4ToEuc2Prod ((Φ l).toEquiv z)).1; let v := (euc4ToEuc2Prod z).2
      u ∈ Metric.closedBall (x₀ l).1 (2 * δ₀ l) ∧
      ((Qv.Q.S.whitney l).extMap ∘ (Φ l).toEquiv) z = (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, v)) := by
    intro u v
    have hΦ_eq : (Φ l).toEquiv z = euc2ProdToEuc4 (u, v) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod ((Φ l).toEquiv z)]
      exact congrArg euc2ProdToEuc4 (Prod.ext rfl (hΦ_snd l z))
    have hsub : (euc4ToEuc2Prod ((Φ l).toEquiv z - euc2ProdToEuc4 ((x₀ l).1, 0))).1 = u - (x₀ l).1 := by
      rw [hΦ_eq, show euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 ((x₀ l).1, 0) = euc2ProdToEuc4 (u - (x₀ l).1, v) by
        ext k; fin_cases k <;> simp [euc2ProdToEuc4], euc4ToEuc2Prod_euc2ProdToEuc4]
    have hdist : ‖u - (x₀ l).1‖ ≤ 2 * δ₀ l := by
      have h1 := swInstC_fst_norm_le (((Φ l).toEquiv z) - euc2ProdToEuc4 ((x₀ l).1, 0))
      rw [hsub] at h1
      exact h1.trans ((mem_ball_iff_norm.mp hz).le.trans ((hδ_le l).1.trans (hδ_le l).2))
    exact ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hdist, by change (Qv.Q.S.whitney l).extMap _ = _; rw [hΦ_eq]⟩
  have hShear_disj (i j : J_don) (hij : i ≠ j) (hl : swInstC_base (Sel := Sel) i = swInstC_base (Sel := Sel) j)
      {u' v : Euc 2} (hv_le : ‖v‖ ≤ R_mid (swInstC_base (Sel := Sel) i))
      (hi : ‖u' - ((z_p i).1 + σ (swInstC_base (Sel := Sel) i) ‖v‖ • φ_str (swInstC_base (Sel := Sel) i) ((R i.1).num.offset i.2) v)‖ ≤ 2 * ρ_w i)
      (hj : ‖u' - ((z_p j).1 + σ (swInstC_base (Sel := Sel) i) ‖v‖ • φ_str (swInstC_base (Sel := Sel) i) ((R j.1).num.offset j.2) v)‖ ≤ 2 * ρ_w j) : False := by
    let l := swInstC_base (Sel := Sel) i
    have hα_pos : 0 < |(R i.1).num.offset i.2 - (R j.1).num.offset j.2| :=
      abs_pos.mpr (sub_ne_zero.mpr (swFinal03_sameBase_offset_and_pole_ne hGood hij hl).2.2)
    have htri : ‖(z_p i).1 - (z_p j).1‖ ≤
        ‖((z_p i).1 + σ l ‖v‖ • φ_str l ((R i.1).num.offset i.2) v) - u'‖ +
        ‖u' - ((z_p j).1 + σ l ‖v‖ • φ_str l ((R j.1).num.offset j.2) v)‖ +
        ‖σ l ‖v‖ • (φ_str l ((R j.1).num.offset j.2) v - φ_str l ((R i.1).num.offset i.2) v)‖ := by
      have hid : (z_p i).1 - (z_p j).1 = (((z_p i).1 + σ l ‖v‖ • φ_str l ((R i.1).num.offset i.2) v) - u') +
          (u' - ((z_p j).1 + σ l ‖v‖ • φ_str l ((R j.1).num.offset j.2) v)) +
          σ l ‖v‖ • (φ_str l ((R j.1).num.offset j.2) v - φ_str l ((R i.1).num.offset i.2) v) := by rw [smul_sub]; abel
      have h1 := norm_add_le (((z_p i).1 + σ l ‖v‖ • φ_str l ((R i.1).num.offset i.2) v) - u')
        (u' - ((z_p j).1 + σ l ‖v‖ • φ_str l ((R j.1).num.offset j.2) v))
      have h2 := norm_add_le ((((z_p i).1 + σ l ‖v‖ • φ_str l ((R i.1).num.offset i.2) v) - u') +
        (u' - ((z_p j).1 + σ l ‖v‖ • φ_str l ((R j.1).num.offset j.2) v)))
        (σ l ‖v‖ • (φ_str l ((R j.1).num.offset j.2) v - φ_str l ((R i.1).num.offset i.2) v))
      rw [hid]; linarith
    have hdiff : ‖σ l ‖v‖ • (φ_str l ((R j.1).num.offset j.2) v - φ_str l ((R i.1).num.offset i.2) v)‖ <
        (c_z l / 4) * |(R i.1).num.offset i.2 - (R j.1).num.offset j.2| := by
      rw [norm_smul, Real.norm_of_nonneg (hσ l ‖v‖).1, norm_sub_rev]
      have hlip := hφ_lip l i j v rfl hl.symm (hv_le.trans (hRmid_bd l).2.2)
      have hmul := mul_le_mul_of_nonneg_left hv_le (mul_nonneg (hL0 l) hα_pos.le)
      have hlt := mul_lt_mul_of_pos_right (hLR l) hα_pos
      exact ((mul_le_of_le_one_left (norm_nonneg _) (hσ l ‖v‖).2).trans (hlip.trans hmul)).trans_lt (by linarith)
    rw [norm_sub_rev] at hi; nlinarith [hSep_ij i j hl, hρw_ij i j hij hl, hcz0 l, hα_pos]
  have hSubThin (i : J_don) := swInstC_hdonThin_sub_thinPuncBox (R := R) i (hd_props i).1 ((hd_props i).2.1.trans (by norm_num))
  have hThinBox (i : J_don) := (hInfo i).2.2.2.2.2.2.2.1 (half_pos (hd_props i).1) (hd_props i).2.2 (by linarith [(hd_props i).2.1])
  have hMid_to_thin (k : J_don) {y : M}
      (hy : y ∈ ((((R k.1).torus k.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap) ''
        {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ < d_thin k}) :
      y ∈ swGroupCThinPuncBox ((R k.1).torus k.2) (d_thin k / 2) :=
    hSubThin k (by rcases hy with ⟨w, hw, rfl⟩; exact ⟨w, ⟨hw.1.le, hw.2.le⟩, rfl⟩)
  have hDT_to_thin (k : J_don) {y : M}
      (hy : y ∈ ((((R k.1).torus k.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap) ''
        {w : Euc4 | r_res (swInstC_base (Sel := Sel) k) ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
          ‖(euc4ToEuc2Prod w).1‖ ≤ r_exp k ∧ ‖(euc4ToEuc2Prod w).2‖ < d_thin k}) :
      y ∈ swGroupCThinPuncBox ((R k.1).torus k.2) (d_thin k / 2) :=
    hSubThin k (by rcases hy with ⟨w, hw, rfl⟩; exact ⟨w, ⟨hw.2.1.trans (hr_props k).2.1.le, hw.2.2.le⟩, rfl⟩)
  have hDT_to_res (k : J_don) {y : M}
      (hy : y ∈ ((((R k.1).torus k.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap) ''
        {w : Euc4 | r_res (swInstC_base (Sel := Sel) k) ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
          ‖(euc4ToEuc2Prod w).1‖ ≤ r_exp k ∧ ‖(euc4ToEuc2Prod w).2‖ < d_thin k}) :
      y ∈ swGroupCReserveCollar ((R k.1).torus k.2) (r_res (swInstC_base (Sel := Sel) k)) := by
    rcases hy with ⟨w, hw, rfl⟩
    exact ⟨w, ⟨hw.1, hw.2.1.trans (hr_props k).2.1.le, hw.2.2.le.trans ((hd_props k).2.1.trans (by norm_num))⟩, rfl⟩
  have hRim_to_half (k : J_don) {y : M}
      (hy : y ∈ ((((R k.1).torus k.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap) ''
        {w : Euc4 | r_exp k ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1}) :
      y ∈ swGroupCHalfPuncBox ((R k.1).torus k.2) := by
    rcases hy with ⟨w, hw, rfl⟩; exact ⟨w, ⟨hw.2.1, hw.2.2⟩, rfl⟩
  have hRim_to_res (k : J_don) {y : M}
      (hy : y ∈ ((((R k.1).torus k.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap) ''
        {w : Euc4 | r_exp k ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1}) :
      y ∈ swGroupCReserveCollar ((R k.1).torus k.2) (r_res (swInstC_base (Sel := Sel) k)) := by
    rcases hy with ⟨w, hw, rfl⟩; exact ⟨w, ⟨(hr_props k).1.trans hw.1, hw.2.1, hw.2.2⟩, rfl⟩
  have hOut_sub : ∀ i : J_don, (A_out i).F '' cdx25B_annulus ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i := by
    intro i y hy; let l := swInstC_base (Sel := Sel) i; let x := swFinalGroupF_owner Sel i
    rcases h4zone i y hy with ⟨u', v, hball, hv_gt, hv_le, _, rfl, hnotNS⟩ |
        ⟨⟨u', v, hball, hv_gt, rfl⟩, hHd⟩ | hDT | hRim
    · obtain ⟨hu_ball, hΦ⟩ := hΦ_ball_u l hball
      have hv_eq : (euc4ToEuc2Prod (euc2ProdToEuc4 ((z_p i).1 + u', v))).2 = v := by rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hv_eq] at hΦ; rw [hΦ] at hnotNS ⊢
      have hC := hCyl_clear l _ hu_ball v hv_gt (hv_le.trans (hRmid_bd l).2.1)
      exact ⟨⟨⟨hC.2.1 i rfl, hC.2.2.2.2.2.2.2 hnotNS x.1⟩,
        fun hZ => by rcases Set.mem_iUnion.mp hZ with ⟨z, hz⟩; exact hC.2.2.2.1 (Set.mem_iUnion.mpr ⟨z.1, hz⟩)⟩, hC.2.2.1⟩
    · have hTh := hMid_to_thin i hHd
      have hHalf := (hThinBox i).1 hTh
      have hnotRet : ((Qv.Q.S.whitney l).extMap ∘ (Φ l).toEquiv) (euc2ProdToEuc4 (u', v)) ∉ S1.B.swarmRetainedBase S1.ρ l :=
        hRetGuard l _ hball (by rw [hΦ_snd l, euc4ToEuc2Prod_euc2ProdToEuc4]; exact (hRmid_bd l).1.trans hv_gt)
      exact ⟨⟨⟨hHalf_N i hHalf, Set.disjoint_left.mp ((hThinBox i).2 x.1) ⟨hTh, hnotRet⟩⟩,
        Set.disjoint_left.mp (hInfo i).2.2.2.2.1 hHalf⟩, Set.disjoint_left.mp (hInfo i).2.2.2.2.2.1 hHalf⟩
    · have hTh := hDT_to_thin i hDT
      have hHalf := (hThinBox i).1 hTh
      have hnotRet := Set.disjoint_right.mp (hGood.h04A.hRet l) (swInstC_resCollar_sub_Zres hGood i le_rfl (hDT_to_res i hDT))
      exact ⟨⟨⟨hHalf_N i hHalf, Set.disjoint_left.mp ((hThinBox i).2 x.1) ⟨hTh, hnotRet⟩⟩,
        Set.disjoint_left.mp (hInfo i).2.2.2.2.1 hHalf⟩, Set.disjoint_left.mp (hInfo i).2.2.2.2.2.1 hHalf⟩
    · have hHalf := hRim_to_half i hRim
      exact ⟨⟨⟨hHalf_N i hHalf, Set.disjoint_left.mp (swFinalInstC_delayedRim_clear_slotObs hFull hGood i (hr_props i).1 (hr_props i).2.2 x.1) hRim⟩,
        Set.disjoint_left.mp (hInfo i).2.2.2.2.1 hHalf⟩, Set.disjoint_left.mp (hInfo i).2.2.2.2.2.1 hHalf⟩
  have hLow_vs_any (a b : J_don) (hab : a ≠ b) {ua va : Euc 2}
      (hba : (Φ (swInstC_base (Sel := Sel) a)).toEquiv (euc2ProdToEuc4 ((z_p a).1 + ua, va)) ∈
        Metric.ball (euc2ProdToEuc4 ((x₀ (swInstC_base (Sel := Sel) a)).1, 0)) (δ_far (swInstC_base (Sel := Sel) a)))
      (hva_gt : (S1.ρ (swInstC_base (Sel := Sel) a)).1 < ‖va‖) (hva_le : ‖va‖ ≤ R_mid (swInstC_base (Sel := Sel) a))
      (hsha : ‖ua - σ (swInstC_base (Sel := Sel) a) ‖va‖ • φ_str (swInstC_base (Sel := Sel) a) ((R a.1).num.offset a.2) va‖ ≤ 2 * ρ_w a)
      (hmb : ((Qv.Q.S.whitney (swInstC_base (Sel := Sel) a)).extMap ∘ (Φ (swInstC_base (Sel := Sel) a)).toEquiv)
        (euc2ProdToEuc4 ((z_p a).1 + ua, va)) ∈ (A_out b).F '' cdx25B_annulus) : False := by
    let la := swInstC_base (Sel := Sel) a; let lb := swInstC_base (Sel := Sel) b
    obtain ⟨hua_b, hΦa⟩ := hΦ_ball_u la hba
    rw [show (euc4ToEuc2Prod (euc2ProdToEuc4 ((z_p a).1 + ua, va))).2 = va from by rw [euc4ToEuc2Prod_euc2ProdToEuc4]] at hΦa
    have hCa := hCyl_clear la _ hua_b va hva_gt (hva_le.trans (hRmid_bd la).2.1)
    rcases h4zone b _ hmb with ⟨ub, vb, hbb, hvb_gt, hvb_le, hshb, hEq, _⟩ |
        ⟨⟨ub, vb, hbb, hvb_gt, hEq⟩, hHd⟩ | hDT | hRim
    · by_cases hlab : la = lb
      · have hEqW : (Qv.Q.S.whitney la).extMap ((Φ la).toEquiv (euc2ProdToEuc4 ((z_p a).1 + ua, va))) =
            (Qv.Q.S.whitney la).extMap ((Φ la).toEquiv (euc2ProdToEuc4 ((z_p b).1 + ub, vb))) := by
          change _ = ((Qv.Q.S.whitney lb).extMap ∘ (Φ lb).toEquiv) _ at hEq; rwa [← hlab] at hEq
        have heq_Φ := hInjW la (Metric.ball_subset_ball (hδ_le la).1 hba)
          (Metric.ball_subset_ball (hδ_le la).1 (by rwa [hlab])) hEqW
        have heq_z := (Φ la).toEquiv.injective heq_Φ
        have hu_eq : (z_p a).1 + ua = (z_p b).1 + ub := by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).1) heq_z
        have hv_eq : va = vb := by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).2) heq_z
        have hi' : ‖((z_p a).1 + ua) - ((z_p a).1 + σ la ‖va‖ • φ_str la ((R a.1).num.offset a.2) va)‖ ≤ 2 * ρ_w a := by
          simpa [add_sub_add_left_eq_sub] using hsha
        have hj' : ‖((z_p a).1 + ua) - ((z_p b).1 + σ la ‖va‖ • φ_str la ((R b.1).num.offset b.2) va)‖ ≤ 2 * ρ_w b := by
          rw [hu_eq, hv_eq, hlab]; simpa [add_sub_add_left_eq_sub] using hshb
        exact hShear_disj a b hab hlab hva_le hi' hj'
      · obtain ⟨hub_b, hΦb⟩ := hΦ_ball_u lb hbb
        rw [show (euc4ToEuc2Prod (euc2ProdToEuc4 ((z_p b).1 + ub, vb))).2 = vb from by rw [euc4ToEuc2Prod_euc2ProdToEuc4]] at hΦb
        have hCb := hCyl_clear lb _ hub_b vb hvb_gt (hvb_le.trans (hRmid_bd lb).2.1)
        rw [hΦa, hΦb] at hEq; exact Set.disjoint_left.mp (S1.B.N_separated hlab) (interior_subset hCa.1) (hEq ▸ interior_subset hCb.1)
    · by_cases hlab : la = lb
      · have hEqW : (Qv.Q.S.whitney la).extMap ((Φ la).toEquiv (euc2ProdToEuc4 ((z_p a).1 + ua, va))) =
            (Qv.Q.S.whitney la).extMap ((Φ la).toEquiv (euc2ProdToEuc4 (ub, vb))) := by
          change _ = ((Qv.Q.S.whitney lb).extMap ∘ (Φ lb).toEquiv) _ at hEq; rwa [← hlab] at hEq
        have heq_Φ := hInjW la (Metric.ball_subset_ball (hδ_le la).1 hba) (by rwa [hlab]) hEqW
        have hv_eq : va = vb := by
          have := congrArg (fun z => (euc4ToEuc2Prod z).2) ((Φ la).toEquiv.injective heq_Φ)
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
        have hReq : R_mid (swInstC_base (Sel := Sel) a) = R_mid (swInstC_base (Sel := Sel) b) := congrArg R_mid hlab
        rw [hv_eq] at hva_le; linarith
      · exact hCa.2.2.2.2.2.1 b (Ne.symm hlab) (hΦa ▸ (hInfo b).2.1 ((hThinBox b).1 (hMid_to_thin b hHd)))
    · by_cases hlab : la = lb
      · have hRes := hDT_to_res b hDT
        rw [show r_res (swInstC_base (Sel := Sel) b) = r_res la from congrArg r_res hlab.symm] at hRes
        exact hCa.2.2.2.2.2.2.1 b hlab.symm (hΦa ▸ hRes)
      · exact hCa.2.2.2.2.2.1 b (Ne.symm hlab) (hΦa ▸ (hInfo b).2.1 ((hThinBox b).1 (hDT_to_thin b hDT)))
    · by_cases hlab : la = lb
      · have hRes := hRim_to_res b hRim
        rw [show r_res (swInstC_base (Sel := Sel) b) = r_res la from congrArg r_res hlab.symm] at hRes
        exact hCa.2.2.2.2.2.2.1 b hlab.symm (hΦa ▸ hRes)
      · exact hCa.2.2.2.2.2.1 b (Ne.symm hlab) (hΦa ▸ (hInfo b).2.1 (hRim_to_half b hRim))
  have hOut_pw : Pairwise (Disjoint on fun i : J_don => (A_out i).F '' cdx25B_annulus) := fun i j hij => by
    dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro y hyi hyj
    have hSplit (k : J_don) (hyk : y ∈ (A_out k).F '' cdx25B_annulus) :
        (∃ u' v : Euc 2, (Φ (swInstC_base (Sel := Sel) k)).toEquiv (euc2ProdToEuc4 ((z_p k).1 + u', v)) ∈
          Metric.ball (euc2ProdToEuc4 ((x₀ (swInstC_base (Sel := Sel) k)).1, 0)) (δ_far (swInstC_base (Sel := Sel) k)) ∧
          (S1.ρ (swInstC_base (Sel := Sel) k)).1 < ‖v‖ ∧ ‖v‖ ≤ R_mid (swInstC_base (Sel := Sel) k) ∧
          ‖u' - σ (swInstC_base (Sel := Sel) k) ‖v‖ • φ_str (swInstC_base (Sel := Sel) k) ((R k.1).num.offset k.2) v‖ ≤ 2 * ρ_w k ∧
          y = ((Qv.Q.S.whitney (swInstC_base (Sel := Sel) k)).extMap ∘ (Φ (swInstC_base (Sel := Sel) k)).toEquiv) (euc2ProdToEuc4 ((z_p k).1 + u', v))) ∨
        y ∈ swFinalE1FullDonor R k := by
      rcases h4zone k y hyk with ⟨u', v, h1, h2, h3, h4, h5, _⟩ | ⟨_, hHd⟩ | hDT | hRim
      · exact Or.inl ⟨u', v, h1, h2, h3, h4, h5⟩
      · exact Or.inr ((hInfo k).2.1 ((hThinBox k).1 (hMid_to_thin k hHd)))
      · exact Or.inr ((hInfo k).2.1 ((hThinBox k).1 (hDT_to_thin k hDT)))
      · exact Or.inr ((hInfo k).2.1 (hRim_to_half k hRim))
    rcases hSplit i hyi with ⟨ui, vi, hbi, hvi_gt, hvi_le, hshi, rfl⟩ | hFi
    · exact hLow_vs_any i j hij hbi hvi_gt hvi_le hshi hyj
    · rcases hSplit j hyj with ⟨uj, vj, hbj, hvj_gt, hvj_le, hshj, rfl⟩ | hFj
      · exact hLow_vs_any j i hij.symm hbj hvj_gt hvj_le hshj hyi
      · exact Set.disjoint_left.mp (hGood.h04A.hR_pw hij) hFi hFj
  have hOut_otherD : ∀ i j : J_don, j ≠ i → Disjoint ((A_out i).F '' cdx25B_annulus) (swFinalThinDonor R j) := fun i j hji => by
    rw [Set.disjoint_left]; intro y hyi hyD
    rcases h4zone i y hyi with ⟨u', v, hball, hv_gt, hv_le, _, rfl, _⟩ | ⟨_, hHd⟩ | hDT | hRim
    · obtain ⟨hu_b, hΦ⟩ := hΦ_ball_u (swInstC_base (Sel := Sel) i) hball
      rw [show (euc4ToEuc2Prod (euc2ProdToEuc4 ((z_p i).1 + u', v))).2 = v from by rw [euc4ToEuc2Prod_euc2ProdToEuc4]] at hΦ
      exact (hCyl_clear _ _ hu_b v hv_gt (hv_le.trans (hRmid_bd _).2.1)).2.2.2.2.1 j (hΦ ▸ hyD)
    · exact Set.disjoint_left.mp ((hInfo i).2.2.2.1 j hji) ((hThinBox i).1 (hMid_to_thin i hHd)) hyD
    · exact Set.disjoint_left.mp ((hInfo i).2.2.2.1 j hji) ((hThinBox i).1 (hDT_to_thin i hDT)) hyD
    · exact Set.disjoint_left.mp ((hInfo i).2.2.2.1 j hji) (hRim_to_half i hRim) hyD
  refine ⟨hOut_sub, swFinal98_instCPack_of_U_slot_req hFull hGood.h04A hRim_out hOut_pw hOut_ownD hOut_otherD hOut_sub, fun i y hy => ?_⟩
  let l := swInstC_base (Sel := Sel) i
  rcases h4zone i y hy with ⟨u', v, hball, _, hv_le, _, rfl, _⟩ | ⟨_, hHd⟩ | hDT | hRim
  · obtain ⟨hu_b, hΦ⟩ := hΦ_ball_u l hball
    rw [show (euc4ToEuc2Prod (euc2ProdToEuc4 ((z_p i).1 + u', v))).2 = v from by rw [euc4ToEuc2Prod_euc2ProdToEuc4]] at hΦ
    left; left; rw [hΦ]
    refine ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod ((Φ l).toEquiv (euc2ProdToEuc4 ((z_p i).1 + u', v)))).1, v), ?_, rfl⟩
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 - (x₀ l).1‖ ≤ 2 * δ₀ l ∧ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ (1 + ε_post l) * (S1.ρ l).1
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hu_b, hv_le.trans (hRmid_bd l).2.1⟩
  · rcases hHd with ⟨w, hw, rfl⟩; exact Or.inl (Or.inr ⟨w, ⟨hw.1.le, hw.2.le⟩, rfl⟩)
  · rcases hDT with ⟨w, hw, rfl⟩; exact Or.inl (Or.inr ⟨w, ⟨hw.2.1.trans (hr_props i).2.1.le, hw.2.2.le⟩, rfl⟩)
  · exact Or.inr hRim

end Master4ZoneCloser

#print axioms Poincare4DModern.Core.swFinalInstC_exists_pureQv_retBaseGuard
#print axioms Poincare4DModern.Core.swFinalInstC_cylClear_epsPost
#print axioms Poincare4DModern.Core.swFinalInstC_delayedRim_clear_slotObs
#print axioms Poincare4DModern.Core.swFinalInstC_instCPack_and_hOutSub_of_4zone

end Poincare4DModern.Core
