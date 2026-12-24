/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreSlideSeamD_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B5F1_Stage1BundleAndCollarHelper4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Step 1 Pre-Slide Seam Master: Unconditional `τ_u`-Aware `SwFinalA0B5Stage1Bundle` Builder -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section PreSlideSeamMaster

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

private abbrev S1PSSCap {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (isB : Bool) (i : Bool × S2BPuncIdx Sel) :=
  SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) isB)

/-- **Master Unconditional Stage-1 Bundle Builder (`swFinal99B_step1_preSlideSeam_stage1Bundle`)**:
Assembles `Step1PreSlideSeamC_4D` (`Φ_route ≫ Φ_seam ≫ Φ_flat`) + `Step1BaseCapPushA3_4D`
(`Φ_shift ≫ Φ_exp ≫ Φ_drop`, `τ_u`-aware) + `GroupA0C6`, exporting `SwFinalA0B5Stage1Bundle`,
`hD1_away_disj_push`, and `hD1_out_rampClear` directly aligned with `GroupA0B5_ConcreteNeckCap4D`. -/
theorem swFinal99B_step1_preSlideSeam_stage1Bundle
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, S1PSSCap R false i} {CB_ext : ∀ i, S1PSSCap R true i}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {Z_out_env : Set M} (hZout_cl : IsClosed Z_out_env)
    (hZout_allCores : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, Disjoint Z_out_env (Set.range (G.C y).disc.core))
    (hZout_tori : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) Z_out_env) :
    ∃ (R_src : SwFinalGroupFPosIdx Sel → ℝ)
      (a k_exp : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ)
      (t_p lam c_tot : S2BPuncIdx Sel → ℝ)
      (W_cross : S2BPuncIdx Sel → Set M) (Φ_sub Φ_ch : S2BPuncIdx Sel → Euc4 → M)
      (Z_flank : Set M)
      (D_1 : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
      (τ_u σ_n : S2BPuncIdx Sel → Bool) (scale_1 : S2BPuncIdx Sel → ℝ),
      SwFinalA0B5Stage1Bundle (sep := sep) (R := R) (CA_ext := CA_ext) (CB_ext := CB_ext)
        Z_out_env R_src a k_exp t_p lam c_tot W_cross Φ_sub Φ_ch Z_flank D_1 τ_u σ_n scale_1 ∧
      (∀ (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
        let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
        let c₁ : ℝ := swFinalGroupA4CenterZ1 Sel p
        (∀ j : Fin (swFinalGroupF_g Sel x),
          swFinalGroupA3_germRadius Sel k_exp x j ≤ ‖u'.1 - swFinalGroupA3_germCenter Sel k_exp x j‖) →
        k_exp x i * (3 / 80 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ →
        ∀ w ∈ swFinalGroupA4Usub, w 0 = 0 → |w 2| < 43 / 32 → (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ →
          ¬(w 1 = c₁ ∧ w 3 = 0 ∧ 1 ≤ w 2) → (w 2 < 19 / 16 ∨ ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ < 1 / 64) →
          (D_1 x).disc.core u' ≠ Φ_ch p w) ∧
      (∀ (x : SwFinalGroupFPosIdx Sel) (u' : ClosedD2),
        (∀ i : Fin (swFinalGroupF_n Sel x), k_exp x i * (3 / 80 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖) →
        ‖u'.1‖ ≤ G.r_col x.1 →
        ∀ (i : Fin (swFinalGroupF_n Sel x)) (w : Euc4), w ∈ swFinalGroupA4Usub →
          |w 0| ≤ 1 / 16 → 5 / 8 < |w 1| → |w 1| ≤ 21 / 32 →
          1 < ‖euc4SndCLM w‖ → ‖euc4SndCLM w‖ ≤ 17 / 16 →
          (D_1 x).disc.core u' ≠ Φ_sub ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ w) := by
  classical
  obtain ⟨R_src, a, t_p, lam, c_tot, δ_lo, W_cross, Φ_sub, Φ_ch, Z_flank, Z_ramp,
    S_route, S_pre, K_seam, Φ_route, Φ_seam, Φ_pre, Φ_flat, τ_u, σ_n, d_germ, B⟩ :=
    s1pssC_build_preFlat_bundle hFull h04A hZout_cl hZout_allCores hZout_tori
  let pOf (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) : S2BPuncIdx Sel :=
    ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
  have hpOf_inj (x : SwFinalGroupFPosIdx Sel) : Function.Injective (pOf x) := fun i j h =>
    (swFinalGroupF_puncEquiv Sel x).injective (by simpa [pOf] using h)
  have hc1_bd (p : S2BPuncIdx Sel) : |swFinalGroupA4CenterZ1 Sel p| ≤ 57 / 200 := by
    unfold swFinalGroupA4CenterZ1; split_ifs <;> norm_num
  have hΦch_pw : Pairwise (Disjoint on fun p : S2BPuncIdx Sel => Φ_ch p '' swFinalGroupA4Usub) := fun p q hpq => by
    change Disjoint (Φ_ch p '' swFinalGroupA4Usub) (Φ_ch q '' swFinalGroupA4Usub)
    rw [B.hΦch_img p, B.hΦch_img q]; exact B.hpw hpq
  have hD0_noAxis : ∀ (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
      let p : S2BPuncIdx Sel := pOf x i
      d_germ p ≤ ‖u'.1 - p.2.1.1‖ → ‖u'.1 - p.2.1.1‖ ≤ a x i →
      ∀ w ∈ s1bpKShiftCore (swFinalGroupA4CenterZ1 Sel p),
        Φ_flat p (Φ_pre p ((G.C x.1).disc.core u')) = Φ_ch p w →
        ¬(w 1 = swFinalGroupA4CenterZ1 Sel p ∧ w 3 = 0) := fun x i u' hdg hle w hw hEq =>
    B.hPre_noCore x i u' ((B.hd0 (pOf x i)).1.trans_le hdg) hle w
      (s1bp_KShiftTall_sub_Usub (hc1_bd (pOf x i)) (s1bp_KShiftCore_sub_KShiftTall _ hw))
      (by linarith [hw.1]) (by linarith [(B.hδ_lo (pOf x i)).2, hw.2.2.1]) hw.2.2.2 hEq
  obtain ⟨D_1, k_exp, Φ_shift, Φ_exp, Φ_drop, scale_1,
    hk_bd, hscale1_bd, h1B_out, h1B_map, hD1_in, hD1_out, hD1_fr_col, hD1_germ, hD1_away⟩ :=
    swFinal99B_step1_stage1_posW0_hiExpand_drop_allPosBranches R_src a B.hR B.ha0 B.ha_R B.ha_sep
      Φ_ch B.hΦch_cd B.hΦch_bij B.hΦch_inj hΦch_pw B.hΦch_cleanK Φ_pre Φ_flat S_pre τ_u σ_n d_germ
      B.hSpre_cl B.hSpre_cleanK B.hSpre_fix B.hSpre_disj_otherCh B.hd0 B.hFlat_out B.hFlat_germ
      B.hAnn_1 B.hSpre_bdy B.hCh_bdy hD0_noAxis B.hD0_small_on_core B.hCore_out_clear
  obtain ⟨hN_br, hUbase_cl, hUbase_bdy, hUbase_col⟩ := swFinalA0C6_ubaseObs_closed_and_clear_coreBdry hFull h04A
  have hCol_pw := swFinalA0C6_nativeCollar_pw hFull h04A
  have hBdy_ch := (swFinalA0C6_bdyCh_and_hiClear hFull h04A B.hW_base B.hΦW B.hlam
    (fun p => by have h := B.htp p; split_ifs at h ⊢; exact ⟨h.1, by linarith [h.2]⟩; exact h)
    B.hcd B.hbij B.hMod B.hEval B.hΦch_inj B.hΦch_img B.hΦch_eq).1
  let Φ_1B (p : S2BPuncIdx Sel) : SmoothDiffeo4D M := (Φ_shift p).trans ((Φ_exp p).trans (Φ_drop p))
  have hClass := s1pssD_classify_D1_core B hk_bd h1B_out h1B_map hD1_in hD1_out
  have hDisj_otherCore : ∀ x₁ x₂ : SwFinalGroupFPosIdx Sel, x₁ ≠ x₂ →
      Disjoint ((D_1 x₁).disc.core '' {u' : ClosedD2 |
          (∀ i, k_exp x₁ i * (3 / 80 : ℝ) ≤ ‖u'.1 - (pOf x₁ i).2.1.1‖) ∧ ‖u'.1‖ ≤ G.r_col x₁.1})
        ((G.C x₂.1).disc.core '' {v : ClosedD2 | v ∉ Sel.P x₂.1} ∪
          Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x₂.1).map) := by
    intro x₁ x₂ hne; rw [Set.disjoint_left]; rintro _ ⟨u₁, ⟨hfar, hu_rcol⟩, rfl⟩ hmem
    have hfar64 : ∀ i, k_exp x₁ i * (1 / 64 : ℝ) ≤ ‖u₁.1 - (pOf x₁ i).2.1.1‖ := fun i => by linarith [(hk_bd x₁ i).1, hfar i]
    rcases hClass x₁ u₁ hfar64 with ⟨hEq, hu_notP⟩ | ⟨i, hpos, hlt, hEq, hSr⟩ | ⟨i, _, _, w', hw'U, hEq, hw'2l, _, _, _, _, hnoCore, _⟩
    · rw [hEq] at hmem; rcases hmem with ⟨v, hv_notP, hvEq⟩ | ⟨q, hqEq⟩
      · exact Sel.pair_disj_off_P x₁.1 x₂.1 (fun h => hne (Subtype.ext h)) u₁ v hu_notP hv_notP hvEq.symm
      · exact G.open_disj x₁.1 u₁ (mem_ball_zero_iff.mpr (hu_rcol.trans_lt (G.hr_col x₁.1).2))
          (hqEq ▸ Or.inl (Or.inl (mem_iUnion.mpr ⟨x₂.1.1, by rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨_, swFinalA0C6_parBdry_mem_torus sep x₂.1 q⟩)⟩)))
    · let p := pOf x₁ i
      by_cases hx2y : x₂.1 = (Sel.partner p.1 p.2).1
      · rcases hmem with ⟨v, _, hvEq⟩ | ⟨q, hqEq⟩
        · have hne_yp : (Sel.partner p.1 p.2).1 ≠ p.1 := fun h => hne (Subtype.ext (hx2y.trans h).symm)
          obtain ⟨q₀, hq₀⟩ := B.hRoute_coreAll p hne_yp _ ⟨v, by rw [← hx2y, hvEq, hEq]⟩
          exact hne_yp (B.hIso x₁ i u₁ hpos hlt.le _ q₀ hq₀.symm).1
        · exact Set.disjoint_left.mp (B.hSroute_disj_Zopen p) hSr
            (hqEq ▸ Or.inl (Or.inl (mem_iUnion.mpr ⟨x₂.1.1, by rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨_, swFinalA0C6_parBdry_mem_torus sep x₂.1 q⟩)⟩)))
      · exact Set.disjoint_left.mp (B.hSroute_disj_obs p) hSr
          (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨x₂, hne.symm, hx2y⟩, hmem.imp (fun h => Set.image_subset_range _ _ h) id⟩)))
    · let p := pOf x₁ i
      have hgt1 : 1 < ‖euc4SndCLM w'‖ := by
        have hsq := s1pssD_snd_norm_sq w'; nlinarith [norm_nonneg (euc4SndCLM w'), sq_nonneg (w' 3), (B.hδ_lo p).1]
      rw [hEq] at hmem
      by_cases hx2y : x₂.1 = (Sel.partner p.1 p.2).1
      · rcases hmem with ⟨v, _, hvEq⟩ | ⟨q, hqEq⟩
        · exact hnoCore ⟨v, by rw [← hx2y]; exact hvEq⟩
        · exact (B.hΦch_ext p w' hw'U hgt1).1 x₂.1.1
            (hqEq ▸ by rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨_, swFinalA0C6_parBdry_mem_torus sep x₂.1 q⟩))
      · have hw'_sub : Φ_ch p w' ∈ Φ_sub p '' swFinalGroupA4Usub := B.hΦch_img p ▸ ⟨w', hw'U, rfl⟩
        have hBR := B.hW_base p (B.hΦW p hw'_sub)
        rcases hmem with ⟨v, _, hvEq⟩ | ⟨q, hqEq⟩
        · exact hBR.2 (Or.inr (Or.inr (Or.inr (Or.inl (mem_iUnion.mpr ⟨⟨x₂.1, hx2y⟩, v, hvEq⟩)))))
        · exact hBR.2 (Or.inr (Or.inr (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨x₂.1, hx2y⟩, q, hqEq⟩)))))
  have hDisj_otherDock : ∀ x₁ x₂ : SwFinalGroupFPosIdx Sel, x₁ ≠ x₂ → ∀ i₂ : Fin (swFinalGroupF_n Sel x₂),
      Disjoint ((D_1 x₁).disc.core '' {u' : ClosedD2 |
          (∀ i, k_exp x₁ i * (3 / 80 : ℝ) ≤ ‖u'.1 - (pOf x₁ i).2.1.1‖) ∧ ‖u'.1‖ ≤ G.r_col x₁.1})
        (Φ_ch (pOf x₂ i₂) '' swFinalGroupA4Usub) := by
    intro x₁ x₂ hne i₂; rw [Set.disjoint_left]; rintro _ ⟨u₁, ⟨hfar, hu_rcol⟩, rfl⟩ hmem
    have hfar64 : ∀ i, k_exp x₁ i * (1 / 64 : ℝ) ≤ ‖u₁.1 - (pOf x₁ i).2.1.1‖ := fun i => by linarith [(hk_bd x₁ i).1, hfar i]
    rcases hClass x₁ u₁ hfar64 with ⟨hEq, _⟩ | ⟨i, _, _, _, hSr⟩ | ⟨i, _, _, w', hw'U, hEq, _, _, _, _, _, _, _⟩
    · exact Set.disjoint_left.mp (B.hInner_rcol (pOf x₂ i₂) x₁.1) (subset_closure (B.hΦch_img _ ▸ hmem)) ⟨u₁, hu_rcol, hEq.symm⟩
    · have hpne : pOf x₂ i₂ ≠ pOf x₁ i := fun h => hne (Subtype.ext (congrArg Sigma.fst h).symm)
      exact Set.disjoint_left.mp (B.hSroute_disj_obs (pOf x₁ i)) hSr
        (Or.inr (mem_iUnion.mpr ⟨⟨pOf x₂ i₂, hpne⟩, subset_closure (B.hΦch_img _ ▸ hmem)⟩))
    · have hpne : pOf x₁ i ≠ pOf x₂ i₂ := fun h => hne (Subtype.ext (congrArg Sigma.fst h))
      exact Set.disjoint_left.mp (hΦch_pw hpne) ⟨w', hw'U, hEq.symm⟩ hmem
  refine ⟨R_src, a, k_exp, t_p, lam, c_tot, W_cross, Φ_sub, Φ_ch, Z_flank, D_1, τ_u, σ_n, scale_1,
    { hR := B.hR, ha0 := B.ha0, ha_R := B.ha_R, ha_sep := B.ha_sep, hk_bd := hk_bd, hscale1_bd := hscale1_bd,
      hlam := B.hlam, hct := B.hct, htp := B.htp, hsep := B.hsep, hZout_tori := hZout_tori,
      hW_base := B.hW_base, hΦW := B.hΦW, hcd := B.hcd, hbij := B.hbij, hinj := B.hinj, hpw := B.hpw, hlf := B.hlf,
      hMod := B.hMod, hWall := B.hWall, hAwall := B.hAwall, hEval := B.hEval, hExt := B.hExt,
      hRampClear := B.hRampClear, hStrip_otherTor := B.hStrip_otherTor, hZf := B.hZf,
      hFlankC := B.hFlankC, hFlankS := B.hFlankS, hParEq := B.hParEq,
      hΦch_cd := B.hΦch_cd, hΦch_bij := B.hΦch_bij, hΦch_inj := B.hΦch_inj, hΦch_img := B.hΦch_img,
      hΦch_cleanK := B.hΦch_cleanK, hΦch_eq := B.hΦch_eq, hΦch_wall5 := B.hΦch_wall5, hΦch_ext := B.hΦch_ext,
      hΦch_sig17 := B.hΦch_sig17, hBdy_ch := hBdy_ch, hD1_fr_col := hD1_fr_col, hD1_germ := hD1_germ,
      hD1_inj_out := fun x u₁ hu₁ u₂ hu₂ hEq => by
        by_cases hSameBall : ∃ i, ‖u₁.1 - (pOf x i).2.1.1‖ < a x i ∧ ‖u₂.1 - (pOf x i).2.1.1‖ < a x i
        · rcases hSameBall with ⟨i, h1, h2⟩
          let p := pOf x i
          have h1' := hD1_in x i u₁ h1; have h2' := hD1_in x i u₂ h2
          rw [h1', h2'] at hEq
          have hcEq : (G.C x.1).disc.core u₁ = (G.C x.1).disc.core u₂ :=
            (Φ_pre p).toHomeomorph.injective ((Φ_flat p).toHomeomorph.injective
              ((Φ_1B p).toHomeomorph.injective hEq))
          exact (B.hIso x i u₁ (lt_of_lt_of_le (by linarith [(hk_bd x i).1]) (hu₁ i)) h1.le x.1 u₂ hcEq).2.symm
        · have hnoSame : ∀ i, ‖u₁.1 - (pOf x i).2.1.1‖ < a x i → a x i ≤ ‖u₂.1 - (pOf x i).2.1.1‖ := fun i h1 =>
            not_lt.mp fun h2 => hSameBall ⟨i, h1, h2⟩
          have hnoSame2 : ∀ i, ‖u₂.1 - (pOf x i).2.1.1‖ < a x i → a x i ≤ ‖u₁.1 - (pOf x i).2.1.1‖ := fun i h2 =>
            not_lt.mp fun h1 => hSameBall ⟨i, h1, h2⟩
          have hC3_ne_C1 : ∀ (i : Fin (swFinalGroupF_n Sel x)) (w' : Euc4) (v : ClosedD2),
              w' ∈ swFinalGroupA4Usub → Φ_ch (pOf x i) w' ∉ Set.range (G.C (Sel.partner x.1 (swFinalGroupF_puncEquiv Sel x i)).1).disc.core →
              Φ_ch (pOf x i) w' ≠ (G.C x.1).disc.core v := fun i w' v hw'U hno hE => by
            let p := pOf x i
            by_cases hS : x.1 = (Sel.partner p.1 p.2).1
            · exact hno ⟨v, by rw [← hS]; exact hE.symm⟩
            · exact (B.hW_base p (B.hΦW p (B.hΦch_img p ▸ ⟨w', hw'U, rfl⟩))).2
                (Or.inr (Or.inr (Or.inr (Or.inl (mem_iUnion.mpr ⟨⟨x.1, hS⟩, v, hE.symm⟩)))))
          rcases hClass x u₁ hu₁ with ⟨hE1, hP1⟩ | ⟨i₁, hp1, hl1, hE1, hS1⟩ | ⟨i₁, _, hl1, w₁, hw1U, hE1, _, _, _, _, _, hnc1, _⟩ <;>
          rcases hClass x u₂ hu₂ with ⟨hE2, hP2⟩ | ⟨i₂, hp2, hl2, hE2, hS2⟩ | ⟨i₂, _, hl2, w₂, hw2U, hE2, _, _, _, _, _, hnc2, _⟩
          · by_contra hne; exact Sel.self_inj_off_P x.1 u₁ u₂ hP1 hP2 hne (hE1.symm.trans (hEq.trans hE2))
          · exact absurd (hE2.symm.trans (hEq.symm.trans hE1)) (B.hRoute_noHit_ownOut x i₂ u₂ u₁ hp2 hl2 (hnoSame2 i₂ hl2))
          · exact absurd (hE2.symm.trans (hEq.symm.trans hE1)) (hC3_ne_C1 i₂ w₂ u₁ hw2U hnc2)
          · exact absurd (hE1.symm.trans (hEq.trans hE2)) (B.hRoute_noHit_ownOut x i₁ u₁ u₂ hp1 hl1 (hnoSame i₁ hl1))
          · have hne : pOf x i₁ ≠ pOf x i₂ := fun h => by
              have hi := hpOf_inj x h; subst hi; exact hSameBall ⟨i₁, hl1, hl2⟩
            exact absurd (hEq ▸ hS1) (Set.disjoint_left.mp (B.hSroute_pw hne.symm) hS2)
          · have hne : pOf x i₁ ≠ pOf x i₂ := fun h => by
              have hi := hpOf_inj x h; subst hi; exact hSameBall ⟨i₁, hl1, hl2⟩
            exact False.elim (Set.disjoint_left.mp (B.hSroute_disj_obs (pOf x i₁)) hS1
              (Or.inr (mem_iUnion.mpr ⟨⟨pOf x i₂, hne.symm⟩, subset_closure (B.hΦch_img _ ▸ ⟨w₂, hw2U, hE2.symm.trans hEq.symm⟩)⟩)))
          · exact absurd (hE1.symm.trans (hEq.trans hE2)) (hC3_ne_C1 i₁ w₁ u₂ hw1U hnc1)
          · have hne : pOf x i₂ ≠ pOf x i₁ := fun h => by
              have hi := hpOf_inj x h; subst hi; exact hSameBall ⟨i₂, hl1, hl2⟩
            exact False.elim (Set.disjoint_left.mp (B.hSroute_disj_obs (pOf x i₂)) hS2
              (Or.inr (mem_iUnion.mpr ⟨⟨pOf x i₁, hne.symm⟩, subset_closure (B.hΦch_img _ ▸ ⟨w₁, hw1U, hE1.symm.trans hEq⟩)⟩)))
          · have hne : pOf x i₁ ≠ pOf x i₂ := fun h => by
              have hi := hpOf_inj x h; subst hi; exact hSameBall ⟨i₁, hl1, hl2⟩
            exact absurd ⟨w₂, hw2U, hE2.symm.trans hEq.symm⟩ (Set.disjoint_left.mp (hΦch_pw hne) ⟨w₁, hw1U, hE1.symm⟩),
      hD1_out_clear_v6 := fun x u' hlt1 hfar => by
        have hfar64 : ∀ i, k_exp x i * (1 / 64 : ℝ) ≤ ‖u'.1 - (pOf x i).2.1.1‖ := fun i => by linarith [(hk_bd x i).1, hfar i]
        rcases hClass x u' hfar64 with ⟨hEq, _⟩ | ⟨i, _, _, _, hSr⟩ | ⟨i, _, _, w', hw'U, hEq, hw'2l, _, _, _, hw'3, _, _⟩
        · rw [hEq]; exact fun h => G.open_disj x.1 u' (mem_ball_zero_iff.mpr hlt1) (s1pssC_v6StepDKbB_sub_s2bZopen h)
        · exact fun h => Set.disjoint_left.mp (B.hSroute_disj_Zopen (pOf x i)) hSr (s1pssC_v6StepDKbB_sub_s2bZopen h)
        · rw [hEq]
          have hgt1 : 1 < ‖euc4SndCLM w'‖ := by
            have hsq := s1pssD_snd_norm_sq w'; nlinarith [norm_nonneg (euc4SndCLM w'), sq_nonneg (w' 3), (B.hδ_lo (pOf x i)).1]
          exact B.hΦch_wall5 (pOf x i) w' hw'U hgt1 (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))),
      hD1_out_in_Ubase := fun x u' hfar hu_rcol => by
        have hfar64 : ∀ i, k_exp x i * (1 / 64 : ℝ) ≤ ‖u'.1 - (pOf x i).2.1.1‖ := fun i => by linarith [(hk_bd x i).1, hfar i]
        rcases hClass x u' hfar64 with ⟨hEq, hu_notP⟩ | ⟨i, hpos, hlt, hEq, hSr⟩ | ⟨i, _, _, w', hw'U, hEq, hw'2l, _, _, _, _, hnoCore, _⟩
        · rw [hEq]; exact s1pssD_unmoved_in_Ubase h04A hZout_allCores hN_br x u' hu_notP (hu_rcol.trans_lt (G.hr_col x.1).2)
        · let p := pOf x i
          have hnot_obs := Set.disjoint_left.mp (B.hSroute_disj_obs p) hSr
          refine ⟨⟨⟨⟨⟨by by_contra h; exact hnot_obs (Or.inl (Or.inl (Or.inl (Or.inr h)))),
            fun h => hnot_obs (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))⟩, ?_⟩,
            fun h => hnot_obs (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))⟩,
            fun h => hnot_obs (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))⟩,
            fun h => hnot_obs (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))⟩
          intro hZ; rcases mem_iUnion.mp hZ with ⟨⟨z, hzP⟩, v, hvEq⟩
          by_cases hzy : z = (Sel.partner p.1 p.2).1
          · have hne_yp : (Sel.partner p.1 p.2).1 ≠ p.1 := fun h => x.2 (show Sel.P x.1 = ∅ by
              change Sel.P p.1 = ∅; rw [← h, ← hzy]; exact hzP)
            obtain ⟨q₀, hq₀⟩ := B.hRoute_coreAll p hne_yp _ ⟨v, by rw [← hzy, hvEq, hEq]⟩
            exact hne_yp (B.hIso x i u' hpos hlt.le _ q₀ hq₀.symm).1
          · exact hnot_obs (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨z, hzP, hzy⟩, v, hvEq⟩))))
        · rw [hEq]
          have hgt1 : 1 < ‖euc4SndCLM w'‖ := by
            have hsq := s1pssD_snd_norm_sq w'; nlinarith [norm_nonneg (euc4SndCLM w'), sq_nonneg (w' 3), (B.hδ_lo (pOf x i)).1]
          have hown : swFinalGroupF_owner Sel (true, pOf x i) = x := Subtype.ext rfl
          have hmem := (B.hΦch_ext (pOf x i) w' hw'U hgt1).2 hnoCore
          rwa [hown] at hmem,
      hD1_out_S1 := fun x u' hfar hu_rcol => by
        have hfar64 : ∀ i, k_exp x i * (1 / 64 : ℝ) ≤ ‖u'.1 - (pOf x i).2.1.1‖ := fun i => by linarith [(hk_bd x i).1, hfar i]
        rcases hClass x u' hfar64 with ⟨hEq, _⟩ | ⟨i, _, _, _, hSr⟩ | ⟨i, _, _, w', hw'U, hEq, hw'2l, _, _, _, _, _, _⟩
        · rw [hEq]; exact fun h => G.open_disj x.1 u' (mem_ball_zero_iff.mpr (hu_rcol.trans_lt (G.hr_col x.1).2))
            (Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1.1, h⟩)))
        · exact fun h => Set.disjoint_left.mp (B.hSroute_disj_Zopen (pOf x i)) hSr (Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1.1, h⟩)))
        · rw [hEq]
          have hgt1 : 1 < ‖euc4SndCLM w'‖ := by
            have hsq := s1pssD_snd_norm_sq w'; nlinarith [norm_nonneg (euc4SndCLM w'), sq_nonneg (w' 3), (B.hδ_lo (pOf x i)).1]
          exact (B.hΦch_ext (pOf x i) w' hw'U hgt1).1 x.1.1,
      hD1_out_Zstrip := fun x u' hfar _ => by
        have hfar64 : ∀ i, k_exp x i * (1 / 64 : ℝ) ≤ ‖u'.1 - (pOf x i).2.1.1‖ := fun i => by linarith [(hk_bd x i).1, hfar i]
        rcases hClass x u' hfar64 with ⟨hEq, _⟩ | ⟨i, _, _, _, hSr⟩ | ⟨i, _, _, w', hw'U, hEq, _, _, _, _, _, _, hflk⟩
        · rw [hEq]; exact fun h => Set.disjoint_left.mp (B.hZf.2.1 x.1) ⟨u', rfl⟩ h.1
        · exact fun h => Set.disjoint_left.mp (B.hSroute_disj_obs (pOf x i)) hSr
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h.1)))))))))
        · rw [hEq]; rintro ⟨hZf, hNotHi⟩
          rcases hflk with h17 | h38
          · exact hNotHi (mem_iUnion.mpr ⟨pOf x i, w', ⟨hw'U, h17⟩, rfl⟩)
          · exact B.hZf_ch_lt38 (pOf x i) w' hw'U h38 hZf,
      hD1_out_pw := fun x₁ x₂ hne => by
        dsimp only; rw [Set.disjoint_left]; rintro m ⟨u₁, ⟨hfar1, hr1⟩, rfl⟩ ⟨u₂, ⟨hfar2, hr2⟩, hEq⟩
        have hf1 : ∀ i, k_exp x₁ i * (1 / 64 : ℝ) ≤ ‖u₁.1 - (pOf x₁ i).2.1.1‖ := fun i => by linarith [(hk_bd x₁ i).1, hfar1 i]
        have hf2 : ∀ i, k_exp x₂ i * (1 / 64 : ℝ) ≤ ‖u₂.1 - (pOf x₂ i).2.1.1‖ := fun i => by linarith [(hk_bd x₂ i).1, hfar2 i]
        rcases hClass x₁ u₁ hf1 with ⟨hE1, hP1⟩ | ⟨i₁, _, _, _, hS1⟩ | ⟨i₁, _, _, w₁, hw1U, hE1, _, _, _, _, _, _, _⟩
        · exact Set.disjoint_left.mp (hDisj_otherCore x₂ x₁ hne.symm) ⟨u₂, ⟨hfar2, hr2⟩, rfl⟩ (Or.inl ⟨u₁, hP1, hE1.symm.trans hEq.symm⟩)
        · rcases hClass x₂ u₂ hf2 with ⟨hE2, hP2⟩ | ⟨i₂, _, _, _, hS2⟩ | ⟨i₂, _, _, w₂, hw2U, hE2, _, _, _, _, _, _, _⟩
          · exact Set.disjoint_left.mp (hDisj_otherCore x₁ x₂ hne) ⟨u₁, ⟨hfar1, hr1⟩, rfl⟩ (Or.inl ⟨u₂, hP2, hE2.symm.trans hEq⟩)
          · have hpne : pOf x₁ i₁ ≠ pOf x₂ i₂ := fun h => hne (Subtype.ext (congrArg Sigma.fst h))
            exact Set.disjoint_left.mp (B.hSroute_pw hpne) hS1 (hEq ▸ hS2)
          · exact Set.disjoint_left.mp (hDisj_otherDock x₁ x₂ hne i₂) ⟨u₁, ⟨hfar1, hr1⟩, rfl⟩ ⟨w₂, hw2U, hE2.symm.trans hEq⟩
        · exact Set.disjoint_left.mp (hDisj_otherDock x₂ x₁ hne.symm i₁) ⟨u₂, ⟨hfar2, hr2⟩, rfl⟩ ⟨w₁, hw1U, hE1.symm.trans hEq.symm⟩,
      hD1_out_disj_otherCore := hDisj_otherCore,
      hD1_out_disj_otherDock := hDisj_otherDock,
      hCol_ubaseObs := fun x => ⟨hUbase_cl x, hUbase_bdy x, hUbase_col x⟩,
      hCol_pw := hCol_pw },
    fun x i u' _ hge w hwU hw0 hw2 hw17 hno hcond => hD1_away x i u' hge w hwU hw0 hw2 hw17 hno hcond,
    fun x u' hfar _ i₂ w hwU hw0 h58 h21 hgt1 h17 hEq => by
      have hfar64 : ∀ i, k_exp x i * (1 / 64 : ℝ) ≤ ‖u'.1 - (pOf x i).2.1.1‖ := fun i => by linarith [(hk_bd x i).1, hfar i]
      have hwZr : Φ_sub (pOf x i₂) w ∈ Z_ramp := B.hZr_in (pOf x i₂) w hwU hw0 h58 h21 hgt1 h17
      rcases hClass x u' hfar64 with ⟨hE, _⟩ | ⟨i, _, _, _, hSr⟩ | ⟨i, _, _, w', hw'U, hE, _, _, _, hw'1, _, _, _⟩
      · exact Set.disjoint_left.mp (B.hZr_cores x.1) hwZr ⟨u', hE.symm.trans hEq⟩
      · exact Set.disjoint_left.mp (B.hSroute_disj_obs (pOf x i)) hSr
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hEq.symm ▸ hwZr)))))))))
      · by_cases hi : i = i₂
        · subst hi
          have hsub_ch : Φ_sub (pOf x i) w = Φ_ch (pOf x i) w :=
            (B.hΦch_eq (pOf x i) w hwU (Or.inr (Or.inl (by linarith)))).symm
          have hww := B.hΦch_inj (pOf x i) hw'U hwU (hE.symm.trans (hEq.trans hsub_ch))
          have htri := abs_add_le (w' 1 - swFinalGroupA4CenterZ1 Sel (pOf x i)) (swFinalGroupA4CenterZ1 Sel (pOf x i))
          rw [sub_add_cancel, hww] at htri; rw [hww] at hw'1; linarith [hc1_bd (pOf x i)]
        · have hpne : pOf x i ≠ pOf x i₂ := fun h => hi (hpOf_inj x h)
          have hmem_sub : (D_1 x).disc.core u' ∈ Φ_sub (pOf x i) '' swFinalGroupA4Usub := B.hΦch_img (pOf x i) ▸ ⟨w', hw'U, hE.symm⟩
          exact Set.disjoint_left.mp (B.hpw hpne) hmem_sub ⟨w, hwU, hEq.symm⟩⟩

end PreSlideSeamMaster

#print axioms Poincare4DModern.Core.swFinal99B_step1_preSlideSeam_stage1Bundle

end Poincare4DModern.Core
