/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C7B2_BackArcDisjSub4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Group A0C7: Back-Arc Exterior Clearance & Global Pairwise Disjointness
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C7_BackArcClear4D`)

Zero `SwFinal_99B*` dependency module exporting `swA0C7_backArc_clear_and_pw`: constructs
`δ_back : S2BPuncIdx Sel → ℝ` (`0 < δ_back p ≤ 1 / 64`) such that on `swA0C7BackShellDom`,
`swA0C7PsiBack` lands in `swFinalGroupA6UbaseExact ... Z_out_env (owner p)`, clears `v6StepDKbB Qv`,
all `S1.T l`, own `(G.C (partner p)).disc.core`, `Z_extra_back p`, `Z_flank`, and
`Φ_sub p '' {w ∈ swFinalGroupA4Usub | |w 1| ≤ 5/8}`, and is globally pairwise disjoint across `p ≠ q`.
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

section GroupA0C7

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

private abbrev A0C7Cap {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (isB : Bool) (i : Bool × S2BPuncIdx Sel) :=
  SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) isB)

/-- **Extended Main Theorem (`swA0C7_backArc_clear_pw_lf_baseRoom`)**:
Same construction as `swA0C7_backArc_clear_and_pw`, also exposing `swFinalGroupA6BaseRoom` membership
and `LocallyFinite` of the back-arc exterior shells. -/
theorem swA0C7_backArc_clear_pw_lf_baseRoom
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, A0C7Cap R false i} {CB_ext : ∀ i, A0C7Cap R true i}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {Z_out_env Z_flank : Set M} {Z_extra_back : S2BPuncIdx Sel → Set M}
    {t_p lam c_tot : S2BPuncIdx Sel → ℝ} {Φ_sub : S2BPuncIdx Sel → Euc4 → M}
    (hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4)
    (hct : ∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16)
    (htp : ∀ p, if ((Sel.partner p.1 p.2).1).2.1.isLeft then
        -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 2)
      else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4))
    (hsep : ∀ p q : S2BPuncIdx Sel, p ≠ q →
      (Sel.partner p.1 p.2).1 = (Sel.partner q.1 q.2).1 → lam p / 4 + lam q / 4 < |t_p p - t_p q|)
    (hMod : ∀ p, ∀ z ∈ swFinalGroupA4Usub,
      Φ_sub p z ∈ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D ↔
        ‖euc4SndCLM z‖ ≤ 1)
    (hEval : ∀ p (s₁ s₂ r_v : ℝ) (u_d : Euc 2), 3 / 4 ≤ r_v → ‖u_d‖ = 1 →
      (swFinalGroupA4IsB Sel p = false → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_d)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u_d))) ∧
      (swFinalGroupA4IsB Sel p = true → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_d)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0) (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
          ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u_d))))
    (hParEq : ∀ p (l : Qv.Q.S.κ) (sgn : Bool) (α ρ : ℝ) (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hA hB),
      S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 = .parallelTorus l sgn α ρ hα hρ0 hρ hA hB →
      ∀ (θ φ : BoundaryS1) (v : Euc 2),
        (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
        ‖v‖ ≤ 1 + c_tot p →
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap θ.1 φ.1 v) =
          (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v)))
    (hZout_cl : IsClosed Z_out_env)
    (hZout_arc : ∀ p, Disjoint (swA0C7BackArc S1 Sel t_p lam c_tot p) Z_out_env)
    (hZflank_cl : IsClosed Z_flank)
    (hZflank_arc : ∀ p, Disjoint (swA0C7BackArc S1 Sel t_p lam c_tot p) Z_flank)
    (hZeb_cl : ∀ p, IsClosed (Z_extra_back p))
    (hZeb_arc : ∀ p, Disjoint (swA0C7BackArc S1 Sel t_p lam c_tot p) (Z_extra_back p)) :
    ∃ δ_back : S2BPuncIdx Sel → ℝ,
      (∀ p, 0 < δ_back p ∧ δ_back p ≤ 1 / 64) ∧
      (∀ p, ∀ z ∈ swA0C7BackShellDom (swFinalGroupA4IsB Sel p) (δ_back p),
        let m := swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) z
        m ∈ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_out_env (swFinalGroupF_owner Sel (true, p)) ∧
        m ∉ v6StepDKbB Qv ∧
        (∀ l : Qv.Q.S.κ, m ∉ (S1.T l).stage.toThickened.thickening) ∧
        m ∉ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core ∧
        m ∉ Z_extra_back p ∧
        m ∉ Z_flank ∧
        m ∉ Φ_sub p '' {w ∈ swFinalGroupA4Usub | |w 1| ≤ 5 / 8} ∧
        m ∈ swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_out_env p) ∧
      Pairwise (Disjoint on fun p : S2BPuncIdx Sel =>
        swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) ''
          swA0C7BackShellDom (swFinalGroupA4IsB Sel p) (δ_back p)) ∧
      LocallyFinite (fun p : S2BPuncIdx Sel =>
        swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) ''
          swA0C7BackShellDom (swFinalGroupA4IsB Sel p) (δ_back p)) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hReg := swA0C7_psiBack_regular_and_overlap hlam hct htp hEval hParEq
  have htp_isB (p : S2BPuncIdx Sel) :
      if swFinalGroupA4IsB Sel p then -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4)
      else -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 2) := by
    have h := htp p; cases hS : ((Sel.partner p.1 p.2).1).2.1 <;> simpa [swFinalGroupA4IsB, hS] using h
  have hArc_cpt (p : S2BPuncIdx Sel) : IsCompact (swA0C7BackArc S1 Sel t_p lam c_tot p) :=
    (swA0C7_backArcDom_isCompact _).image_of_continuousOn ((hReg p).1.continuousOn.mono (swA0C7_backArcDom_sub_Uback _))
  obtain ⟨hArc_pw, hArc_lf⟩ := swA0C7_backArc_pw_and_lf (S1 := S1) (Sel := Sel) hlam hct htp_isB hsep
  let U_req (p : S2BPuncIdx Sel) : Set M :=
    swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_out_env p ∩
      (Set.range (G.C (Sel.partner p.1 p.2).1).disc.core)ᶜ ∩ (Z_extra_back p)ᶜ ∩ Z_flankᶜ
  have hUreq_open (p : S2BPuncIdx Sel) : IsOpen (U_req p) :=
    (((swFinalGroupA6_baseRoom_open_and_Ubase_bridge hFull h04A hZout_cl p).2.1.inter
      (isCompact_range (G.C (Sel.partner p.1 p.2).1).disc.core.continuous).isClosed.isOpen_compl).inter
      (hZeb_cl p).isOpen_compl).inter hZflank_cl.isOpen_compl
  have hArc_sub_Ureq (p : S2BPuncIdx Sel) : swA0C7BackArc S1 Sel t_p lam c_tot p ⊆ U_req p :=
    swA0C7_backArc_sub_Ureq hFull h04A hlam hct htp_isB hZout_arc hZflank_arc hZeb_arc p
  obtain ⟨W_arc, hW_open, hW_cov, hW_sub, hW_pw, hW_lf⟩ :=
    swFinal_exists_pairwiseDisjoint_lf_openRooms (swA0C7BackArc S1 Sel t_p lam c_tot) U_req
      (fun p => (hArc_cpt p).isClosed) hArc_pw hArc_lf hUreq_open hArc_sub_Ureq
  have hDeltaEx (p : S2BPuncIdx Sel) :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 64 ∧
        ∀ z ∈ swA0C7BackShellDom (swFinalGroupA4IsB Sel p) δ,
          swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) z ∈ W_arc p ∧
          swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) z ∉ v6StepDKbB Qv ∧
          ∀ l : Qv.Q.S.κ, swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) z ∉ (S1.T l).stage.toThickened.thickening := by
    let isB := swFinalGroupA4IsB Sel p
    let O_p : Set Euc4 := swA0C7Uback (swA0C7BackL isB) ∩ swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) ⁻¹' W_arc p
    have hO_open : IsOpen O_p := (hReg p).1.continuousOn.isOpen_inter_preimage (swA0C7Uback_isOpen _) (hW_open p)
    have hO_cov : swA0C7BackArcDom isB ⊆ O_p := fun z hz => ⟨swA0C7_backArcDom_sub_Uback isB hz, hW_cov p ⟨z, hz, rfl⟩⟩
    obtain ⟨η, hη0, hηsub⟩ := (swA0C7_backArcDom_isCompact isB).exists_thickening_subset_open hO_open hO_cov
    let K_ang : Set (Euc 2) := (fun z : Euc4 => (euc4ToEuc2Prod (swA0C7BackCoord isB (t_p p) (lam p) (c_tot p) z)).1) '' swA0C7BackArcDom isB
    have hKang_cpt : IsCompact K_ang := by
      refine (swA0C7_backArcDom_isCompact isB).image_of_continuousOn ?_
      have h1 : ∀ z, (euc4ToEuc2Prod (swA0C7BackCoord isB (t_p p) (lam p) (c_tot p) z)).1 =
          if isB then WithLp.toLp 2 ![-(19 / 16) + (25 / 6) * z 1, t_p p + lam p * z 0]
          else WithLp.toLp 2 ![t_p p + lam p * z 0, z 1] := by
        intro z; unfold swA0C7BackCoord; cases isB <;> simp [euc4ToEuc2Prod_euc2ProdToEuc4]
      simp_rw [h1]; cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
          fin_cases i
          · exact continuous_const.add (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous)
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous)).continuousOn
      · exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
          fin_cases i
          · exact continuous_const.add (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous)
          · exact continuous_const.add (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous))).continuousOn
    have hpar : S1.isParTorus (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 :=
      (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).2.2
    obtain ⟨_, ε_tor, _, _, _, _, _, hεt0, _, _, hDisj_tor⟩ :=
      swP1Wire02_stage1_parTorus_v6KbB_clear_exteriorRoom (sep := sep) hFull h04A.hClear
        (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 hpar K_ang hKang_cpt
        (by rintro _ ⟨z, hz, rfl⟩; have h := (swA0C7_backCoord_mem_and_far isB (hlam p) (hct p) (htp_isB p) (swA0C7_backArcDom_sub_Uback isB hz)).1; exact ⟨h.1, h.2.1⟩)
        (by rintro _ ⟨z, hz, rfl⟩; have h := (swA0C7_backCoord_mem_and_far isB (hlam p) (hct p) (htp_isB p) (swA0C7_backArcDom_sub_Uback isB hz)).2.2.2.2.1
            linarith [show (1 / 16 : ℝ) < (7 / 16 : ℝ) ^ 2 by norm_num])
        (by rintro _ ⟨z, hz, rfl⟩; exact (swA0C7_backCoord_mem_and_far isB (hlam p) (hct p) (htp_isB p) (swA0C7_backArcDom_sub_Uback isB hz)).2.2.2.2.2)
        ∅ isClosed_empty (disjoint_empty _)
    let δ : ℝ := min (1 / 64) (min (η / 2) ε_tor)
    have hδ0 : 0 < δ := lt_min (by norm_num) (lt_min (half_pos hη0) hεt0)
    have hδ64 : δ ≤ 1 / 64 := min_le_left _ _
    have hδη : δ < η := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hη0)
    have hδε : δ ≤ ε_tor := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨δ, hδ0, hδ64, fun z hz => ?_⟩
    have hr_gt1 : 1 < ‖euc4SndCLM z‖ := by nlinarith [hz.2.2.1, norm_nonneg (euc4SndCLM z)]
    have hr_le : ‖euc4SndCLM z‖ ≤ 1 + δ := by nlinarith [hz.2.2.2, hδ0, norm_nonneg (euc4SndCLM z)]
    let u₀ : Euc 2 := ‖euc4SndCLM z‖⁻¹ • euc4SndCLM z
    have hu₀1 : ‖u₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
    let z₀ : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![z 0, z 1], u₀)
    have hz₀_mem : z₀ ∈ swA0C7BackArcDom isB := by
      refine ⟨by change |z 0| ≤ 1 / 16; exact hz.1, by change |z 1| ≤ _; exact hz.2.1, ?_⟩
      have hs : euc4SndCLM z₀ = u₀ := by ext i; fin_cases i <;> rfl
      rw [hs, hu₀1]
    have hdist : dist z z₀ < η := by
      rw [dist_eq_norm]
      have hdiff : z - z₀ = euc2ProdToEuc4 (0, (‖euc4SndCLM z‖ - 1) • u₀) := by
        have h1 : (‖euc4SndCLM z‖ - 1) • u₀ = euc4SndCLM z - u₀ := by
          rw [sub_smul, one_smul]; dsimp only [u₀]; rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
        rw [h1]; ext i; fin_cases i <;> simp [z₀, euc2ProdToEuc4, euc4SndCLM, euc4ToEuc2Prod]
      rw [hdiff]
      have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), (‖euc4SndCLM z‖ - 1) • u₀)‖ ^ 2 = (‖euc4SndCLM z‖ - 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        have hu_sq : (u₀ 0) ^ 2 + (u₀ 1) ^ 2 = 1 := by
          have := EuclideanSpace.norm_sq_eq u₀; rw [Fin.sum_univ_two, hu₀1] at this
          simp only [Real.norm_eq_abs, sq_abs] at this; linarith
        simp only [euc2ProdToEuc4, mkEuc4, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
          WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        nlinarith [hu_sq]
      nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), (‖euc4SndCLM z‖ - 1) • u₀)), hr_gt1, hr_le, hδη]
    have hz_W : swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) z ∈ W_arc p :=
      (hηsub (Metric.mem_thickening_iff.mpr ⟨z₀, hz₀_mem, hdist⟩)).2
    have hz_U : z ∈ swA0C7Uback (swA0C7BackL isB) := ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith, by linarith⟩
    have ha_in_K : (euc4ToEuc2Prod (swA0C7BackCoord isB (t_p p) (lam p) (c_tot p) z)).1 ∈ K_ang := by
      refine ⟨z₀, hz₀_mem, ?_⟩
      unfold swA0C7BackCoord; cases isB <;>
        simp only [Bool.false_eq_true, ↓reduceIte, euc4ToEuc2Prod_euc2ProdToEuc4] <;> rfl
    have hnv := (swA0C7_backCoord_mem_and_far isB (hlam p) (hct p) (htp_isB p) hz_U).2.1
    have hv_band : 1 < ‖(euc4ToEuc2Prod (swA0C7BackCoord isB (t_p p) (lam p) (c_tot p) z)).2‖ ∧
        ‖(euc4ToEuc2Prod (swA0C7BackCoord isB (t_p p) (lam p) (c_tot p) z)).2‖ ≤ 1 + ε_tor := by
      rw [hnv]; exact ⟨by nlinarith [(hct p).1], by nlinarith [(hct p).1, (hct p).2, hr_le, hδε]⟩
    have hIn_shell : swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) z ∈
        ((S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 ∘ sub24Prot_torAngleChart) ''
          (euc2ProdToEuc4 '' (K_ang ×ˢ {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1 + ε_tor})) := by
      rw [swA0C7_psiBack_eq_torAngleChart]
      exact ⟨swA0C7BackCoord isB (t_p p) (lam p) (c_tot p) z,
        ⟨⟨(euc4ToEuc2Prod _).1, (euc4ToEuc2Prod _).2⟩, ⟨ha_in_K, hv_band⟩, euc2ProdToEuc4_euc4ToEuc2Prod _⟩, rfl⟩
    refine ⟨hz_W, fun hv6 => Set.disjoint_left.mp hDisj_tor hIn_shell (Or.inl (Or.inr hv6)),
      fun l hl => Set.disjoint_left.mp hDisj_tor hIn_shell
        (Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l, hl⟩)))))⟩
  choose δ_back hδ_pos hδ_64 hδ_prop using hDeltaEx
  refine ⟨δ_back, fun p => ⟨hδ_pos p, hδ_64 p⟩, fun p z hz => ?_, fun p q hpq => ?_,
    hW_lf.subset fun p => by rintro _ ⟨z, hz, rfl⟩; exact (hδ_prop p z hz).1⟩
  · obtain ⟨hW, hv6, hS1⟩ := hδ_prop p z hz
    have hU := hW_sub p hW
    have hnotTor : swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) z ∉
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D := fun h =>
      hS1 (swFinalGroupA4Tor Sel p).1 (by rw [S1.stage1_thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨_, h⟩))
    have hUbase := ((swFinalGroupA6_baseRoom_open_and_Ubase_bridge hFull h04A hZout_cl p).2.2.2.2.2.2.2.2.2
      _ hU.1.1.1 hnotTor).2 hU.1.1.2
    exact ⟨hUbase, hv6, hS1, hU.1.1.2, hU.1.2, hU.2,
      swA0C7_psiBack_disj_phiSub_band hlam hct htp_isB hMod hEval hParEq p (hδ_64 p) hz hnotTor, hU.1.1.1⟩
  · exact (hW_pw hpq).mono (by rintro _ ⟨z, hz, rfl⟩; exact (hδ_prop p z hz).1)
      (by rintro _ ⟨z, hz, rfl⟩; exact (hδ_prop q z hz).1)

/-- **Main Theorem (`swA0C7_backArc_clear_and_pw`)**:
Constructs `δ_back : S2BPuncIdx Sel → ℝ` (`0 < δ_back p ≤ 1 / 64`) satisfying all 7 clearance
conditions and global cross-`p ≠ q` pairwise disjointness on `swA0C7BackShellDom`. -/
theorem swA0C7_backArc_clear_and_pw
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, A0C7Cap R false i} {CB_ext : ∀ i, A0C7Cap R true i}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {Z_out_env Z_flank : Set M} {Z_extra_back : S2BPuncIdx Sel → Set M}
    {t_p lam c_tot : S2BPuncIdx Sel → ℝ} {Φ_sub : S2BPuncIdx Sel → Euc4 → M}
    (hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4)
    (hct : ∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16)
    (htp : ∀ p, if ((Sel.partner p.1 p.2).1).2.1.isLeft then
        -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 2)
      else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4))
    (hsep : ∀ p q : S2BPuncIdx Sel, p ≠ q →
      (Sel.partner p.1 p.2).1 = (Sel.partner q.1 q.2).1 → lam p / 4 + lam q / 4 < |t_p p - t_p q|)
    (hMod : ∀ p, ∀ z ∈ swFinalGroupA4Usub,
      Φ_sub p z ∈ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D ↔
        ‖euc4SndCLM z‖ ≤ 1)
    (hEval : ∀ p (s₁ s₂ r_v : ℝ) (u_d : Euc 2), 3 / 4 ≤ r_v → ‖u_d‖ = 1 →
      (swFinalGroupA4IsB Sel p = false → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_d)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u_d))) ∧
      (swFinalGroupA4IsB Sel p = true → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_d)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0) (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
          ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u_d))))
    (hParEq : ∀ p (l : Qv.Q.S.κ) (sgn : Bool) (α ρ : ℝ) (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hA hB),
      S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 = .parallelTorus l sgn α ρ hα hρ0 hρ hA hB →
      ∀ (θ φ : BoundaryS1) (v : Euc 2),
        (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
        ‖v‖ ≤ 1 + c_tot p →
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap θ.1 φ.1 v) =
          (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v)))
    (hZout_cl : IsClosed Z_out_env)
    (hZout_arc : ∀ p, Disjoint (swA0C7BackArc S1 Sel t_p lam c_tot p) Z_out_env)
    (hZflank_cl : IsClosed Z_flank)
    (hZflank_arc : ∀ p, Disjoint (swA0C7BackArc S1 Sel t_p lam c_tot p) Z_flank)
    (hZeb_cl : ∀ p, IsClosed (Z_extra_back p))
    (hZeb_arc : ∀ p, Disjoint (swA0C7BackArc S1 Sel t_p lam c_tot p) (Z_extra_back p)) :
    ∃ δ_back : S2BPuncIdx Sel → ℝ,
      (∀ p, 0 < δ_back p ∧ δ_back p ≤ 1 / 64) ∧
      (∀ p, ∀ z ∈ swA0C7BackShellDom (swFinalGroupA4IsB Sel p) (δ_back p),
        let m := swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) z
        m ∈ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_out_env (swFinalGroupF_owner Sel (true, p)) ∧
        m ∉ v6StepDKbB Qv ∧
        (∀ l : Qv.Q.S.κ, m ∉ (S1.T l).stage.toThickened.thickening) ∧
        m ∉ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core ∧
        m ∉ Z_extra_back p ∧
        m ∉ Z_flank ∧
        m ∉ Φ_sub p '' {w ∈ swFinalGroupA4Usub | |w 1| ≤ 5 / 8}) ∧
      Pairwise (Disjoint on fun p : S2BPuncIdx Sel =>
        swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) ''
          swA0C7BackShellDom (swFinalGroupA4IsB Sel p) (δ_back p)) := by
  obtain ⟨δ_back, hbd, hcl, hpw, _⟩ := swA0C7_backArc_clear_pw_lf_baseRoom hFull h04A hlam hct htp hsep
    hMod hEval hParEq hZout_cl hZout_arc hZflank_cl hZflank_arc hZeb_cl hZeb_arc
  exact ⟨δ_back, hbd, fun p z hz => let h := hcl p z hz; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩, hpw⟩

end GroupA0C7

#print axioms Poincare4DModern.Core.swA0C7_backArc_clear_and_pw

end Poincare4DModern.Core

