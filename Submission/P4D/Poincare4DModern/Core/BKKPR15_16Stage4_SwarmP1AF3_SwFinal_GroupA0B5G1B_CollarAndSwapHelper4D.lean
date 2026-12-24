/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B5G1A_BackSwapPackDef4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Group A0B5G1B: Collar Shrink Clearing `Z_back_col` & Pointwise Flank-Swap Helpers -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section CollarAndSwapHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

/-- Single-branch collar shrink `D_cap x → D_z x` clearing `Z_out_env ∪ Z_obs x ∪ (⋃ x₂ ≠ x, K_ck x₂) ∪ Z_back_col x`. -/
theorem swA0B5G1B_collar_shrink_with_backCol
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    {Z_out_env : Set M} (hZout_cl : IsClosed Z_out_env)
    (hZout_allCores : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Disjoint Z_out_env (Set.range (G.C y).disc.core))
    (hZout_parBdry : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Disjoint Z_out_env (Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) y).map))
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {a k_exp : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ}
    {t_p lam c_tot : S2BPuncIdx Sel → ℝ}
    {W_cross : S2BPuncIdx Sel → Set M} {Φ_sub Φ_ch : S2BPuncIdx Sel → Euc4 → M} {Z_flank : Set M}
    {D_1 D_cap : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {τ_u σ_n : S2BPuncIdx Sel → Bool} {scale_1 : S2BPuncIdx Sel → ℝ}
    (B1 : SwFinalA0B5Stage1Bundle (sep := sep) (R := R) (CA_ext := CA_ext) (CB_ext := CB_ext)
      Z_out_env R_src a k_exp t_p lam c_tot W_cross Φ_sub Φ_ch Z_flank D_1 τ_u σ_n scale_1)
    (hCollar : SwFinalGroupA3CollarFields Sel R_src (swFinalGroupA3_germCenter Sel k_exp)
      (swFinalGroupA3_germRadius Sel k_exp) (swFinalGroupA3_eps Sel))
    (hD_inj : ∀ x, Set.InjOn (D_cap x).disc.extMap
      (handleToEuc4 '' {p_h : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x),
        swFinalGroupA3_germRadius Sel k_exp x j ≤ ‖(p_h.1 : Euc 2) - swFinalGroupA3_germCenter Sel k_exp x j‖}))
    (hD_col_fib : ∀ x (p_h : StandardHandle), G.r_col x.1 ≤ ‖p_h.1.1‖ →
      ∃ v' : ClosedD2, (D_cap x).disc.framing p_h = (G.C x.1).disc.framing (p_h.1, v'))
    (hD_core_out : ∀ x (u' : ClosedD2), (∀ i, k_exp x i * (3 / 80 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖) →
      (D_cap x).disc.core u' = (D_1 x).disc.core u')
    (hCore_in_ch : ∀ x (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
      (∀ j, swFinalGroupA3_germRadius Sel k_exp x j ≤ ‖u'.1 - swFinalGroupA3_germCenter Sel k_exp x j‖) →
      ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ < k_exp x i * (3 / 80 : ℝ) →
      let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
      ∃ w ∈ swFinalGroupA4Usub, (D_cap x).disc.core u' = Φ_ch p w ∧ (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ ∧
        Φ_ch p w ∉ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core)
    (hKck_cl : ∀ x, IsClosed (swA0B5G0Kck D_cap k_exp x))
    (hKck_in_Ubase : ∀ x, swA0B5G0Kck D_cap k_exp x ⊆ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_out_env x)
    (hKck_lf : LocallyFinite (swA0B5G0Kck D_cap k_exp))
    (hKck_pw : Pairwise (Disjoint on swA0B5G0Kck D_cap k_exp))
    (hKck_disj_otherCoreBdry : ∀ x₁ x₂ : SwFinalGroupFPosIdx Sel, x₁ ≠ x₂ →
      Disjoint (swA0B5G0Kck D_cap k_exp x₁)
        ((G.C x₂.1).disc.core '' {v : ClosedD2 | v ∉ Sel.P x₂.1} ∪ Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x₂.1).map))
    {S_back : S2BPuncIdx Sel → Set M}
    (hS_cpt : ∀ p, IsCompact (S_back p)) (hS_lf : LocallyFinite S_back)
    (hS_S1 : ∀ p l, Disjoint (S_back p) ((S1.T l).stage.toThickened.thickening))
    (hS_core : ∀ p z, Disjoint (S_back p) (Set.range (G.C z).disc.core))
    (x : SwFinalGroupFPosIdx Sel) :
    let u := swFinalGroupA3_germCenter Sel k_exp
    let δ := swFinalGroupA3_germRadius Sel k_exp
    let ε_p := swFinalGroupA3_eps Sel
    ∃ D_zx : SmoothCap4D (extra05E_sub25_parBdry x.1),
      (∀ u' : ClosedD2, D_zx.disc.core u' = (D_cap x).disc.core u') ∧
      (∀ p_h : StandardHandle, (∃ j, p_h.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j)) →
        D_zx.disc.framing p_h = (D_cap x).disc.framing p_h) ∧
      (∀ (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
        D_zx.disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) =
          (D_cap x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
      Set.InjOn D_zx.disc.extMap
        (handleToEuc4 '' {p_h : StandardHandle | ∀ j, δ x j ≤ ‖(p_h.1 : Euc 2) - u x j‖}) ∧
      (∀ p_h : StandardHandle, G.r_col x.1 ≤ ‖p_h.1.1‖ →
        ∃ v' : ClosedD2, D_zx.disc.framing p_h = (G.C x.1).disc.framing (p_h.1, v')) ∧
      (∀ p_h : StandardHandle, G.r_col x.1 ≤ ‖p_h.1.1‖ →
        D_zx.disc.framing p_h ∈ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_out_env x) ∧
      (∀ p_h : StandardHandle, G.r_col x.1 ≤ ‖p_h.1.1‖ →
        ∀ x₂ : SwFinalGroupFPosIdx Sel, x₂ ≠ x → D_zx.disc.framing p_h ∉ swA0B5G0Kck D_cap k_exp x₂) ∧
      (∀ p_h : StandardHandle, G.r_col x.1 ≤ ‖p_h.1.1‖ → ∀ p : S2BPuncIdx Sel, D_zx.disc.framing p_h ∉ S_back p) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  intro u δ ε_p
  let pOf (i : Fin (swFinalGroupF_n Sel x)) : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
  let K_ck := swA0B5G0Kck D_cap k_exp
  let Z_obs : Set M := swBBPush06ParBranchP1Obs sep x.1 ∪ swFinalZeroCores G Sel ∪ swFinalTopAll CA_ext CB_ext ∪ swFinalE1ThinDonorUnion R
  let Z_back_col : Set M := (⋃ p, S_back p) ∩ ((D_cap x).disc.framing '' {p_h : StandardHandle | G.r_col x.1 ≤ ‖p_h.1.1‖})
  have hUbase_not_obs {y : M} (hy : y ∈ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_out_env x) : y ∉ Z_obs := by
    rintro (((hP1 | hZ0) | hTop) | hDon)
    · exact hy.1.1.1.1.2 hP1
    · exact hy.1.1.1.2 hZ0
    · exact hy.1.1.2 hTop
    · exact hy.1.2 hDon
  have hZbc_cl : IsClosed Z_back_col :=
    (hS_lf.isClosed_iUnion fun p => (hS_cpt p).isClosed).inter
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image (D_cap x).disc.framing.continuous).isClosed
  have hCol_in_E {u' : Euc 2} (hrc : G.r_col x.1 ≤ ‖u'‖) (j : Fin (swFinalGroupF_g Sel x)) : δ x j ≤ ‖u' - u x j‖ := by
    have htri := norm_add_le (u' - u x j) (u x j); rw [sub_add_cancel] at htri
    nlinarith [hCollar.hu_col_in x j, (B1.hR x).2.1, hCollar.hδ0 x j, hCollar.hε0 x j]
  have hCol_far {u' : Euc 2} (hrc : G.r_col x.1 ≤ ‖u'‖) (i : Fin (swFinalGroupF_n Sel x)) :
      k_exp x i * (3 / 80 : ℝ) ≤ ‖u' - (swFinalGroupF_puncEquiv Sel x i).1.1‖ := by
    have htri := norm_add_le (u' - (swFinalGroupF_puncEquiv Sel x i).1.1) (swFinalGroupF_puncEquiv Sel x i).1.1
    rw [sub_add_cancel] at htri; linarith [B1.ha_R x i, (B1.hR x).2.1, (B1.hk_bd x i).2.2, B1.ha0 x i]
  have hD1_core_col (u' : ClosedD2) (hr : G.r_col x.1 ≤ ‖u'.1‖) :
      (D_1 x).disc.core u' = (G.C x.1).disc.core u' :=
    B1.hD1_fr_col x (u', ⟨0, mem_closedBall_self zero_le_one⟩) hr
  have hDcap_core_col (u' : ClosedD2) (hr : G.r_col x.1 ≤ ‖u'.1‖) :
      (D_cap x).disc.core u' = (G.C x.1).disc.core u' :=
    (hD_core_out x u' (fun i => hCol_far hr i)).trans (hD1_core_col u' hr)
  let Z_all : Set M := ((Z_out_env ∪ Z_obs) ∪ (⋃ x₂ : {x₂ : SwFinalGroupFPosIdx Sel // x₂ ≠ x}, K_ck x₂.1)) ∪ Z_back_col
  have hK_cl : IsClosed (⋃ x₂ : {x₂ : SwFinalGroupFPosIdx Sel // x₂ ≠ x}, K_ck x₂.1) :=
    (hKck_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun x₂ => hKck_cl x₂.1
  have hZall_cl : IsClosed Z_all := ((hZout_cl.union (B1.hCol_ubaseObs x).1).union hK_cl).union hZbc_cl
  have hZall_bdy : Disjoint Z_all (Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x.1).map) := by
    have hK_bdy : Disjoint (⋃ x₂ : {x₂ : SwFinalGroupFPosIdx Sel // x₂ ≠ x}, K_ck x₂.1)
        (Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x.1).map) :=
      Set.disjoint_iUnion_left.mpr fun x₂ => (hKck_disj_otherCoreBdry x₂.1 x x₂.2).mono_right subset_union_right
    have hB_bdy : Disjoint Z_back_col (Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x.1).map) := by
      rw [Set.disjoint_left]; rintro y ⟨hS, _⟩ hBdy
      rcases Set.mem_iUnion.mp hS with ⟨p, hp⟩
      exact Set.disjoint_left.mp (hS_S1 p x.1.1) hp (swA0B5G0_parBdry_sub_thickening (oc := oc) (sep := sep) x.1 hBdy)
    exact (((hZout_parBdry x.1).union_left (B1.hCol_ubaseObs x).2.1).union_left hK_bdy).union_left hB_bdy
  have hCore_Zx : ∀ u' : ClosedD2, (∀ j, δ x j ≤ ‖u'.1 - u x j‖) → (D_cap x).disc.core u' ∉ Z_all := by
    intro u' hE hZ
    rcases hZ with ((hZ | hObs) | hO) | ⟨hS, q_h, hqrc, hqEq⟩
    · by_cases hnear : ∃ i, ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ < k_exp x i * (3 / 80 : ℝ)
      · obtain ⟨i, hi⟩ := hnear; obtain ⟨w, hwU, hwE, hw17, hnotC⟩ := hCore_in_ch x i u' hE hi
        rw [hwE] at hZ; exact ((B1.hΦch_ext (pOf i) w hwU (by linarith)).2 hnotC).2 hZ
      · push Not at hnear; rw [hD_core_out x u' hnear] at hZ
        by_cases hr : ‖u'.1‖ ≤ G.r_col x.1
        · exact (B1.hD1_out_in_Ubase x u' hnear hr).2 hZ
        · push Not at hr; rw [hD1_core_col u' hr.le] at hZ
          exact Set.disjoint_right.mp (hZout_allCores x.1) ⟨u', rfl⟩ hZ
    · by_cases hr : ‖u'.1‖ ≤ G.r_col x.1
      · exact hUbase_not_obs (hKck_in_Ubase x (Or.inl ⟨u', ⟨hE, hr⟩, rfl⟩)) hObs
      · push Not at hr; rw [hDcap_core_col u' hr.le] at hObs
        exact (B1.hCol_ubaseObs x).2.2 u' hr.le hObs
    · rcases Set.mem_iUnion.mp hO with ⟨⟨x₂, hx₂⟩, hm⟩
      by_cases hr : ‖u'.1‖ ≤ G.r_col x.1
      · exact Set.disjoint_left.mp (hKck_pw hx₂) hm (Or.inl ⟨u', ⟨hE, hr⟩, rfl⟩)
      · push Not at hr; rw [hDcap_core_col u' hr.le] at hm
        exact Set.disjoint_left.mp (hKck_disj_otherCoreBdry x₂ x hx₂) hm
          (Or.inl ⟨u', fun hP => (Sel.P_lt_rcol x.1 u' hP).not_ge hr.le, rfl⟩)
    · have hpeq := isEmbedding_handleToEuc4.injective (hD_inj x ⟨q_h, fun j => hCol_in_E hqrc j, rfl⟩
        ⟨(u', ⟨0, mem_closedBall_self zero_le_one⟩), hE, rfl⟩
        (((D_cap x).disc.extMap_eq q_h).trans (hqEq.trans ((D_cap x).disc.extMap_eq (u', ⟨0, mem_closedBall_self zero_le_one⟩)).symm)))
      have hu_rc : G.r_col x.1 ≤ ‖u'.1‖ := by rwa [show u' = q_h.1 from (Prod.mk.inj hpeq).1.symm]
      rcases Set.mem_iUnion.mp hS with ⟨p, hp⟩
      rw [hDcap_core_col u' hu_rc] at hp
      exact Set.disjoint_left.mp (hS_core p x.1) hp ⟨u', rfl⟩
  have hKeep_Zx : ∀ (j : Fin (swFinalGroupF_g Sel x)) (p_h : StandardHandle),
      p_h.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j) →
      (∀ l, δ x l ≤ ‖p_h.1.1 - u x l‖) → (D_cap x).disc.framing p_h ∉ Z_all := by
    intro j p_h hp hE hZ
    have hrc : ‖p_h.1.1‖ < G.r_col x.1 := by
      have htri := norm_add_le (p_h.1.1 - u x j) (u x j); rw [sub_add_cancel] at htri
      rw [Metric.mem_closedBall, dist_eq_norm] at hp; linarith [hCollar.hu_col_in x j, (B1.hR x).2.1]
    have hmem : (D_cap x).disc.framing p_h ∈ K_ck x := Or.inr (Set.mem_iUnion.mpr ⟨j, p_h, ⟨hp, hE, hrc.le⟩, rfl⟩)
    rcases hZ with ((hZ | hObs) | hO) | ⟨_, q_h, hqrc, hqEq⟩
    · exact (hKck_in_Ubase x hmem).2 hZ
    · exact hUbase_not_obs (hKck_in_Ubase x hmem) hObs
    · rcases Set.mem_iUnion.mp hO with ⟨⟨x₂, hx₂⟩, hm⟩; exact Set.disjoint_left.mp (hKck_pw hx₂) hm hmem
    · have hpeq := isEmbedding_handleToEuc4.injective (hD_inj x ⟨q_h, fun l => hCol_in_E hqrc l, rfl⟩
        ⟨p_h, hE, rfl⟩ (((D_cap x).disc.extMap_eq q_h).trans (hqEq.trans ((D_cap x).disc.extMap_eq p_h).symm)))
      rw [hpeq] at hqrc; exact hrc.not_ge hqrc
  obtain ⟨D_zx, h1, h2, h3, h4, h5, h6, h7⟩ := swA0B5F_singleBranch_collar_clear x (Z_x := Z_all)
    hZall_cl hZall_bdy (D_cap x) hCollar (B1.hR x).2.1 (hD_inj x) (hD_col_fib x) hCore_Zx hKeep_Zx
  have hCol_Ubase : ∀ p_h : StandardHandle, G.r_col x.1 ≤ ‖p_h.1.1‖ →
      D_zx.disc.framing p_h ∈ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_out_env x := by
    intro p_h hrc
    obtain ⟨v', hv'⟩ := h5 p_h hrc
    have hN : D_zx.disc.framing p_h ∈ swFinalRoom01_N_br Sel R x := by
      rw [hv']; exact (swFinalRoom01_N_br_props Sel R).2.2.2.1 x ⟨(p_h.1, v'), rfl⟩
    have hnot := h7 p_h hrc
    have hnot1 : D_zx.disc.framing p_h ∉ Z_out_env ∪ Z_obs := fun h =>
      hnot (Set.mem_union_left Z_back_col (Set.mem_union_left _ h))
    have hnotOut : D_zx.disc.framing p_h ∉ Z_out_env := fun h => hnot1 (Set.mem_union_left Z_obs h)
    have hnotObs : D_zx.disc.framing p_h ∉ Z_obs := fun h => hnot1 (Set.mem_union_right Z_out_env h)
    exact ⟨⟨⟨⟨⟨hN, fun h => hnotObs (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ h)))⟩,
      fun h => hnotObs (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ h)))⟩,
      fun h => hnotObs (Set.mem_union_left _ (Set.mem_union_right _ h))⟩,
      fun h => hnotObs (Set.mem_union_right _ h)⟩, hnotOut⟩
  have hCol_notK : ∀ p_h : StandardHandle, G.r_col x.1 ≤ ‖p_h.1.1‖ →
      ∀ x₂ : SwFinalGroupFPosIdx Sel, x₂ ≠ x → D_zx.disc.framing p_h ∉ K_ck x₂ := by
    intro p_h hrc x₂ hne hm
    have hU : D_zx.disc.framing p_h ∈ ⋃ y : {y : SwFinalGroupFPosIdx Sel // y ≠ x}, K_ck y.1 :=
      Set.mem_iUnion.mpr ⟨⟨x₂, hne⟩, hm⟩
    exact h7 p_h hrc (Set.mem_union_left Z_back_col (Set.mem_union_right (Z_out_env ∪ Z_obs) hU))
  have hCol_notS : ∀ p_h : StandardHandle, G.r_col x.1 ≤ ‖p_h.1.1‖ →
      ∀ p : S2BPuncIdx Sel, D_zx.disc.framing p_h ∉ S_back p := by
    intro p_h hrc p hS
    obtain ⟨v₁, hv₁⟩ := h6 p_h hrc
    have hU : D_zx.disc.framing p_h ∈ ⋃ q, S_back q := Set.mem_iUnion.mpr ⟨p, hS⟩
    have hB : D_zx.disc.framing p_h ∈ Z_back_col := ⟨hU, (p_h.1, v₁), hrc, hv₁.symm⟩
    exact h7 p_h hrc (Set.mem_union_right _ hB)
  exact ⟨D_zx, h1, h2, h3, h4, h5, hCol_Ubase, hCol_notK, hCol_notS⟩

/-- Pointwise evaluation of `Φ_back_x x` on the `±1/2` flank swap box inside `Z_core`. -/
theorem swA0B5G1B_swap_pt
    {Sel : Extra05EPunctureSelection G} {Φ_sub : S2BPuncIdx Sel → Euc4 → M}
    {τ_u : S2BPuncIdx Sel → Bool} {Φ_back : S2BPuncIdx Sel → SmoothDiffeo4D M}
    {S_back : S2BPuncIdx Sel → Set M} {Z_core : Set M}
    (hinj : ∀ p, Set.InjOn (Φ_sub p) swFinalGroupA4Usub)
    (hpw : Pairwise (Disjoint on fun p : S2BPuncIdx Sel => Φ_sub p '' swFinalGroupA4Usub))
    (hS_pw : Pairwise (Disjoint on S_back))
    (hPhi_out : ∀ p y, y ∉ S_back p → Φ_back p y = y)
    (hPhi_maps : ∀ p, MapsTo (Φ_back p) (S_back p) (S_back p))
    (hPhi_false : ∀ p, τ_u p = false → S_back p = ∅ ∧ Φ_back p = SmoothDiffeo4D.refl M)
    (hS_in_sub : ∀ p, ∀ y ∈ S_back p, y ∈ Z_core → y ∈ Φ_sub p '' swFinalGroupA4Usub)
    (hPhi_swap : ∀ p (s₁ t w₂ w₃ : ℝ), τ_u p = true → |s₁| ≤ 1 / 1024 → |t| ≤ 1 / 256 →
      (17 / 16 : ℝ) ≤ ‖WithLp.toLp 2 ![w₂, w₃]‖ →
      ‖WithLp.toLp 2 ![w₂, w₃]‖ ≤ (17 / 16 : ℝ) * (1 + 1 / 512) →
      Φ_back p (Φ_sub p (WithLp.toLp 2 ![s₁, 1 / 2 + t, w₂, w₃])) = Φ_sub p (WithLp.toLp 2 ![s₁, -(1 / 2) + t, w₂, w₃]) ∧
      Φ_back p (Φ_sub p (WithLp.toLp 2 ![s₁, -(1 / 2) + t, w₂, w₃])) = Φ_sub p (WithLp.toLp 2 ![s₁, 1 / 2 + t, w₂, w₃]))
    (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) (b_pre : Bool) (s₁ t w₂ w₃ : ℝ)
    (hs1 : |s₁| ≤ 1 / 1024) (ht : |t| ≤ 1 / 256)
    (hlo : (17 / 16 : ℝ) ≤ ‖WithLp.toLp 2 ![w₂, w₃]‖) (hhi : ‖WithLp.toLp 2 ![w₂, w₃]‖ ≤ (17 / 16 : ℝ) * (1 + 1 / 512))
    (hZ : Φ_sub ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
      (WithLp.toLp 2 ![s₁, (if b_pre then (1 / 2 : ℝ) else -(1 / 2)) + t, w₂, w₃]) ∈ Z_core) :
    let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
    swA0B5G_composeFin (swFinalGroupF_n Sel x) (fun k => Φ_back ⟨x.1, swFinalGroupF_puncEquiv Sel x k⟩)
      (Φ_sub p (WithLp.toLp 2 ![s₁, (if b_pre then (1 / 2 : ℝ) else -(1 / 2)) + t, w₂, w₃])) =
      Φ_sub p (WithLp.toLp 2 ![s₁, (if xor b_pre (τ_u p) then (1 / 2 : ℝ) else -(1 / 2)) + t, w₂, w₃]) := by
  intro p
  let pOf (k : Fin (swFinalGroupF_n Sel x)) : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x k⟩
  have hpOf_inj : Function.Injective pOf := fun a b h => (swFinalGroupF_puncEquiv Sel x).injective (by simpa [pOf] using h)
  let b_post : Bool := xor b_pre (τ_u p)
  let w_pre : Euc4 := WithLp.toLp 2 ![s₁, (if b_pre then (1 / 2 : ℝ) else -(1 / 2)) + t, w₂, w₃]
  let w_post : Euc4 := WithLp.toLp 2 ![s₁, (if b_post then (1 / 2 : ℝ) else -(1 / 2)) + t, w₂, w₃]
  have hwU_of (b : Bool) : WithLp.toLp 2 ![s₁, (if b then (1 / 2 : ℝ) else -(1 / 2)) + t, w₂, w₃] ∈ swFinalGroupA4Usub := by
    refine ⟨by simpa using hs1.trans_lt (by norm_num), ?_, ?_⟩
    · change |(if b then (1 / 2 : ℝ) else -(1 / 2)) + t| < 11 / 16
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [abs_lt] <;> constructor <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
    · have hsq : ‖euc4SndCLM (WithLp.toLp 2 ![s₁, (if b then (1 / 2 : ℝ) else -(1 / 2)) + t, w₂, w₃])‖ = ‖WithLp.toLp 2 ![w₂, w₃]‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), s1bp_snd_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hsq]; linarith
  cases hτ : τ_u p
  · have hnotS (k : Fin (swFinalGroupF_n Sel x)) : Φ_sub p w_pre ∉ S_back (pOf k) := by
      intro hS
      by_cases hki : k = i
      · subst hki; rw [(hPhi_false p hτ).1] at hS; exact hS
      · exact Set.disjoint_left.mp (hpw (fun h => hki (hpOf_inj h).symm)) ⟨w_pre, hwU_of b_pre, rfl⟩ (hS_in_sub (pOf k) _ hS hZ)
    rw [swA0B5G_composeFin_eq_id (S := fun k => S_back (pOf k)) (fun k z hz => hPhi_out (pOf k) z hz) hnotS]
    exact congrArg (Φ_sub p) (by simp only [w_pre, Bool.xor_false])
  · have hSw : Φ_back p (Φ_sub p w_pre) = Φ_sub p w_post := by
      have h := hPhi_swap p s₁ t w₂ w₃ hτ hs1 ht hlo hhi
      cases b_pre <;> simp only [w_pre, w_post, b_post, hτ, Bool.false_eq_true, ↓reduceIte, Bool.xor_true, Bool.not_false, Bool.not_true] at h ⊢
      · exact h.2
      · exact h.1
    have hne_pt : Φ_sub p w_post ≠ Φ_sub p w_pre := fun hEq => by
      have hwEq := hinj p (hwU_of b_post) (hwU_of b_pre) hEq
      have h1 := congrArg (fun z : Euc4 => z 1) hwEq
      change (if b_post then (1 / 2 : ℝ) else -(1 / 2)) + t = (if b_pre then (1 / 2 : ℝ) else -(1 / 2)) + t at h1
      have hbp : b_post = !b_pre := by simp only [b_post, hτ, Bool.xor_true]
      rw [hbp] at h1
      cases b_pre <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 <;> linarith
    have hinS : Φ_sub p w_pre ∈ S_back p := by
      by_contra hnot; exact hne_pt (hSw.symm.trans (hPhi_out p _ hnot))
    have hpw_x : Pairwise (Disjoint on fun k : Fin (swFinalGroupF_n Sel x) => S_back (pOf k)) :=
      fun a b hab => hS_pw (fun h => hab (hpOf_inj h))
    have hSw' : Φ_back (pOf i) (Φ_sub p w_pre) =
        Φ_sub p (WithLp.toLp 2 ![s₁, (if xor b_pre true then (1 / 2 : ℝ) else -(1 / 2)) + t, w₂, w₃]) := by
      simpa only [w_post, b_post, hτ] using hSw
    exact (swA0B5G_composeFin_eq_single hpw_x (fun k z hz => hPhi_out (pOf k) z hz) (fun k => hPhi_maps (pOf k)) hinS).trans hSw'

end CollarAndSwapHelpers

#print axioms Poincare4DModern.Core.swA0B5G1B_collar_shrink_with_backCol
#print axioms Poincare4DModern.Core.swA0B5G1B_swap_pt

end Poincare4DModern.Core
