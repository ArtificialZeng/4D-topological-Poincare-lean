/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreSlideSeamC0_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Step 1 Pre-Slide Seam C1: Flat-Germ Lift & `hPre_noCore` Helper -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private flipCoord4 from Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_PartnerOrientation5D

section PreSlideSeamC1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

/-- Per-crossing sheet-lift (`hInvCore → hSheet → hTransv`) and sigma-preserving flat germ `Φ_flat`. -/
theorem s1pssC1_flatGerm_of_preSlideSeam
    {Sel : Extra05EPunctureSelection G}
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {a : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ}
    {d : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Euc 2}
    {t_max s_ring d_ch δ_lo : S2BPuncIdx Sel → ℝ}
    {r_turn r_self : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ}
    {Φ_sub Φ_ch : S2BPuncIdx Sel → Euc4 → M}
    {Φ_route Φ_seam : S2BPuncIdx Sel → SmoothDiffeo4D M}
    (ha0 : ∀ x i, 0 < a x i)
    (ha_R : ∀ x i, ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a x i < R_src x)
    (hIso : ∀ x (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
      0 < ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ →
      ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ ≤ a x i →
      ∀ (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (q : ClosedD2),
        (G.C x.1).disc.core u' = (G.C z).disc.core q → z = x.1 ∧ q = u')
    (hdch0 : ∀ p, 0 < d_ch p)
    (hdch : ∀ p, (Sel.partner p.1 p.2).1 = p.1 → ∀ s ∈ Set.Icc (0 : ℝ) (s_ring p),
      d_ch p ≤ ‖((Sel.partner p.1 p.2).2.1 + (s * t_max p) • d (Sel.partner p.1 p.2).1) - p.2.1.1‖)
    (hr_turn : ∀ i, G.r_col i < r_turn i ∧ r_turn i < 1)
    (hrself_ge : ∀ x : SwFinalGroupFPosIdx Sel, R_src x ≤ r_self x.1)
    (hδ_lo : ∀ p, 0 < δ_lo p ∧ δ_lo p ≤ 1 / 32)
    (hΦch_cd : ∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_ch p) swFinalGroupA4Usub)
    (hΦch_bij : ∀ p, ∀ z ∈ swFinalGroupA4Usub, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_ch p z) ∘ Φ_ch p) z))
    (hΦch_inj : ∀ p, Set.InjOn (Φ_ch p) swFinalGroupA4Usub)
    (hΦch_img : ∀ p, Φ_ch p '' swFinalGroupA4Usub = Φ_sub p '' swFinalGroupA4Usub)
    (hΦch_graphIn : ∀ p (w : Euc4), |w 0| ≤ 1 / 8 → w 1 = swFinalGroupA4CenterZ1 Sel p →
      1 + δ_lo p ≤ w 2 → w 2 ≤ 45 / 32 → w 3 = 0 →
      Φ_ch p w ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core ∧ Φ_ch p w ∉ v6StepDKbB Qv)
    (hInner : ∀ q i, Disjoint (closure (Φ_sub q '' swFinalGroupA4Usub))
      ((G.C i).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_turn i}))
    (hCoreInv : ∀ p (x : M), Φ_route p x ∈ (G.C (Sel.partner p.1 p.2).1).disc.core '' {q : ClosedD2 | G.r_col (Sel.partner p.1 p.2).1 ≤ ‖q.1‖} →
      x ∈ (G.C (Sel.partner p.1 p.2).1).disc.core '' {q : ClosedD2 | r_self (Sel.partner p.1 p.2).1 ≤ ‖q.1‖} ∨
      x ∈ (G.C (Sel.partner p.1 p.2).1).disc.core '' {q : ClosedD2 | ∃ s ∈ Set.Icc (0 : ℝ) (s_ring p),
        dist q.1 ((Sel.partner p.1 p.2).2.1 + (s * t_max p) • d (Sel.partner p.1 p.2).1) < d_ch p / 4})
    (hKseam_sub : ∀ p, {w : Euc4 | |w 0| ≤ 1 / 2048 ∧ |w 1 - swFinalGroupA4CenterZ1 Sel p| ≤ 1 / 2048 ∧
      1 + δ_lo p ≤ w 2 ∧ w 2 ≤ 45 / 32 ∧ |w 3| ≤ 1 / 2048} ⊆ swFinalGroupA4Usub)
    (hSeam_out : ∀ p y', y' ∉ Φ_ch p '' {w : Euc4 | |w 0| ≤ 1 / 2048 ∧ |w 1 - swFinalGroupA4CenterZ1 Sel p| ≤ 1 / 2048 ∧
      1 + δ_lo p ≤ w 2 ∧ w 2 ≤ 45 / 32 ∧ |w 3| ≤ 1 / 2048} → Φ_seam p y' = y')
    (hSeam_coord : ∀ p, ∀ w ∈ swFinalGroupA4Usub, ∃ w' ∈ swFinalGroupA4Usub,
      Φ_seam p (Φ_ch p w) = Φ_ch p w' ∧ w' 1 = w 1 ∧ w' 3 = w 3 ∧
      (w ∈ {w : Euc4 | |w 0| ≤ 1 / 2048 ∧ |w 1 - swFinalGroupA4CenterZ1 Sel p| ≤ 1 / 2048 ∧
        1 + δ_lo p ≤ w 2 ∧ w 2 ≤ 45 / 32 ∧ |w 3| ≤ 1 / 2048} →
       w' ∈ {w : Euc4 | |w 0| ≤ 1 / 2048 ∧ |w 1 - swFinalGroupA4CenterZ1 Sel p| ≤ 1 / 2048 ∧
        1 + δ_lo p ≤ w 2 ∧ w 2 ≤ 45 / 32 ∧ |w 3| ≤ 1 / 2048}))
    (hHitF : ∀ p, ((Φ_route p).trans (Φ_seam p)) ((G.C p.1).disc.core p.2.1) =
      (Φ_ch p ∘ s1bpA3Lhi (swFinalGroupA4CenterZ1 Sel p)) 0)
    (p : S2BPuncIdx Sel) :
    let xOf : SwFinalGroupFPosIdx Sel := ⟨p.1, Finset.ne_empty_of_mem p.2.2⟩
    let iOf : Fin (swFinalGroupF_n Sel xOf) := (swFinalGroupF_puncEquiv Sel xOf).symm p.2
    let Φ_pre : SmoothDiffeo4D M := (Φ_route p).trans (Φ_seam p)
    ∃ (τ_u σ_n : Bool) (Φ_flat : SmoothDiffeo4D M) (d_germ : ℝ),
      0 < d_germ ∧ d_germ ≤ 1 / 32 ∧
      (∀ y' : M, y' ∉ (Φ_ch p ∘ s1bpA3Lhi (swFinalGroupA4CenterZ1 Sel p)) '' Metric.ball (0 : Euc4) (1 / 32) → Φ_flat y' = y') ∧
      (∀ z ∈ Metric.ball (0 : Euc4) d_germ,
        let s_u : ℝ := if τ_u then -1 else 1
        let z_u : Euc4 := WithLp.toLp 2 ![s_u * z 0, z 1, z 2, z 3]
        (Φ_pre.trans Φ_flat) ((G.C p.1).disc.extMap (euc2ProdToEuc4 (p.2.1.1, 0) + z)) =
          (Φ_ch p ∘ s1bpA3Lhi (swFinalGroupA4CenterZ1 Sel p)) (cdxAstraV3B_normalFlip σ_n z_u)) ∧
      (∀ u' : ClosedD2, ‖u'.1 - p.2.1.1‖ ≤ a xOf iOf → u' ≠ p.2.1 →
        Φ_pre ((G.C p.1).disc.core u') ∉
          (Φ_ch p ∘ s1bpA3Lhi (swFinalGroupA4CenterZ1 Sel p)) '' {z ∈ Metric.ball (0 : Euc4) (1 / 32) | z 0 = 0 ∧ z 1 = 0} →
        (Φ_pre.trans Φ_flat) ((G.C p.1).disc.core u') ∉
          (Φ_ch p ∘ s1bpA3Lhi (swFinalGroupA4CenterZ1 Sel p)) '' {z ∈ Metric.ball (0 : Euc4) (1 / 32) | z 0 = 0 ∧ z 1 = 0}) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  intro xOf iOf Φ_pre
  let y := (Sel.partner p.1 p.2).1
  let v₀ := (Sel.partner p.1 p.2).2
  let K_seam : Set Euc4 := {w : Euc4 | |w 0| ≤ 1 / 2048 ∧ |w 1 - swFinalGroupA4CenterZ1 Sel p| ≤ 1 / 2048 ∧
    1 + δ_lo p ≤ w 2 ∧ w 2 ≤ 45 / 32 ∧ |w 3| ≤ 1 / 2048}
  have hc1_bd : |swFinalGroupA4CenterZ1 Sel p| ≤ 57 / 200 := by unfold swFinalGroupA4CenterZ1; split_ifs <;> norm_num
  let F : Euc4 → M := Φ_ch p ∘ s1bpA3Lhi (swFinalGroupA4CenterZ1 Sel p)
  obtain ⟨hF_cd, hF_bij, hF_inj, _⟩ := s1bp_a3_frontChart_props hc1_bd (hΦch_cd p) (hΦch_bij p) (hΦch_inj p)
  have hv0_lt1 : ‖v₀.1‖ < 1 := by
    have hhit := Sel.partner_hit p.1 p.2
    by_cases hS : y = p.1
    · have hS' : (Sel.partner p.1 p.2).1 = p.1 := hS
      have hne : p.2.1 ≠ v₀ := fun h => by
        have hnot : v₀ ∉ Sel.P p.1 := hS' ▸ Sel.partner_not_P p.1 p.2
        rw [← h] at hnot; exact hnot p.2.2
      exact (G.hit_lt_rcol_self p.1 p.2.1 v₀ hne (by rwa [hS'] at hhit)).2.trans (G.hr_col p.1).2
    · exact (G.hit_lt_rcol_pair p.1 y (Ne.symm hS) p.2.1 v₀ hhit).2.trans (G.hr_col y).2
  have hHit_v0 : Φ_pre ((G.C y).disc.core v₀) = F 0 := by rw [← Sel.partner_hit p.1 p.2]; exact hHitF p
  have hInvCore : ∀ δ : ℝ, 0 < δ → ∀ᶠ w : Euc 2 in 𝓝 (0 : Euc 2),
      ∃ q : Euc 2, ‖q - v₀.1‖ < δ ∧ Φ_pre.symm (F (euc2ProdToEuc4 (0, w))) = discCoreMap4D (G.C y).disc q := by
    intro δ hδ0
    let K_chPair : Set (ClosedD2 × ℝ) :=
      {qs | qs.2 ∈ Set.Icc (0 : ℝ) (s_ring p) ∧ dist qs.1.1 (v₀.1 + (qs.2 * t_max p) • d y) ≤ d_ch p / 4}
    have hKchP_cpt : IsCompact K_chPair := (isCompact_univ.prod isCompact_Icc).of_isClosed_subset
      ((isClosed_Icc.preimage continuous_snd).inter
        (isClosed_le ((continuous_subtype_val.comp continuous_fst).dist
          (continuous_const.add ((continuous_snd.mul continuous_const).smul continuous_const))) continuous_const))
      fun _ h => ⟨Set.mem_univ _, h.1⟩
    let K_excl : Set ClosedD2 :=
      {q : ClosedD2 | δ ≤ ‖q.1 - v₀.1‖} ∩ ({q : ClosedD2 | r_self y ≤ ‖q.1‖} ∪ Prod.fst '' K_chPair)
    have hKex_cl : IsClosed K_excl :=
      (isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).inter
        ((isClosed_le continuous_const continuous_subtype_val.norm).union (hKchP_cpt.image continuous_fst).isClosed)
    have hCex_cl : IsClosed ((G.C y).disc.core '' K_excl) :=
      (hKex_cl.isCompact.image (G.C y).disc.core.continuous).isClosed
    have hv0_not : (G.C y).disc.core v₀ ∉ (G.C y).disc.core '' K_excl := by
      rintro ⟨q, ⟨hq_far, hq_src⟩, hqEq⟩
      rcases Sel.partner_unique p.1 p.2 y q hqEq.symm with hEq1 | hEq2
      · have hS : y = p.1 := congrArg Prod.fst hEq1
        have hqp : q = p.2.1 := by have := congrArg Prod.snd hEq1; simpa using this
        rcases hq_src with hself | ⟨⟨q', s⟩, ⟨hs, hd_le⟩, rfl⟩
        · have hR_lt : ‖p.2.1.1‖ < R_src xOf := by
            have h1 := ha_R xOf iOf
            have hp2 : (swFinalGroupF_puncEquiv Sel xOf iOf).1.1 = p.2.1.1 := by simp [iOf]
            rw [hp2] at h1; linarith [ha0 xOf iOf]
          have hge : R_src xOf ≤ r_self p.1 := hrself_ge xOf
          have hself' : r_self y ≤ ‖p.2.1.1‖ := hqp ▸ hself
          rw [← hS] at hge; linarith
        · have hd_ge := hdch p hS s hs
          rw [hqp, dist_eq_norm, norm_sub_rev] at hd_le; linarith [hdch0 p]
      · have hqv : q = v₀ := by have := congrArg Prod.snd hEq2; simpa using this
        have hqf : δ ≤ ‖q.1 - v₀.1‖ := hq_far
        rw [hqv, sub_self, norm_zero] at hqf; linarith
    let g_w : Euc 2 → M := fun w => Φ_pre.symm (F (euc2ProdToEuc4 (0, w)))
    have hg_cont : ContinuousOn g_w (Metric.ball (0 : Euc 2) (1 / 2048)) :=
      Φ_pre.contMDiff_bwd.continuous.comp_continuousOn <|
        hF_cd.continuousOn.comp (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
          fun w hw => mem_ball_zero_iff.mpr (by
            have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), w)‖ ^ 2 = ‖w‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
              simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
            nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), w)), norm_nonneg w, mem_ball_zero_iff.mp hw])
    have hg0 : g_w 0 = (G.C y).disc.core v₀ := by
      change Φ_pre.symm (F 0) = _; rw [← hHit_v0]; exact Φ_pre.toHomeomorph.symm_apply_apply _
    have hO_open : IsOpen (Metric.ball (0 : Euc 2) (1 / 2048) ∩ g_w ⁻¹' ((G.C y).disc.core '' K_excl)ᶜ) :=
      hg_cont.isOpen_inter_preimage Metric.isOpen_ball hCex_cl.isOpen_compl
    filter_upwards [hO_open.mem_nhds ⟨Metric.mem_ball_self (by norm_num), by show g_w 0 ∉ _; rw [hg0]; exact hv0_not⟩]
      with w ⟨hwB, hwNot⟩
    have hw_c (k : Fin 2) : |w k| < 1 / 2048 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w k).trans_lt (mem_ball_zero_iff.mp hwB)
    let wL : Euc4 := s1bpA3Lhi (swFinalGroupA4CenterZ1 Sel p) (euc2ProdToEuc4 (0, w))
    have hwL_K : wL ∈ K_seam := ⟨by change |w 0| ≤ 1 / 2048; linarith [hw_c 0],
      by change |swFinalGroupA4CenterZ1 Sel p + 0 - swFinalGroupA4CenterZ1 Sel p| ≤ _; simp,
      by change 1 + δ_lo p ≤ 11 / 8 + (1 / 512 : ℝ) * w 1; linarith [(hδ_lo p).2, (abs_lt.mp (hw_c 1)).1],
      by change 11 / 8 + (1 / 512 : ℝ) * w 1 ≤ 45 / 32; linarith [(abs_lt.mp (hw_c 1)).2],
      by change |(0 : ℝ)| ≤ 1 / 2048; norm_num⟩
    have hsm_inv (x : M) : Φ_seam p ((Φ_seam p).symm x) = x := (Φ_seam p).toHomeomorph.apply_symm_apply x
    have hSm_mem : (Φ_seam p).symm (Φ_ch p wL) ∈ Φ_ch p '' K_seam := by
      by_contra hnot
      have hfix := hSeam_out p ((Φ_seam p).symm (Φ_ch p wL)) hnot
      rw [hsm_inv] at hfix
      exact hnot (hfix ▸ ⟨wL, hwL_K, rfl⟩)
    rcases hSm_mem with ⟨w', hw'K, hw'Eq⟩
    obtain ⟨w'', hw''U, hE'', h1'', h3'', _⟩ := hSeam_coord p w' (hKseam_sub p hw'K)
    have hw''_eq : w'' = wL := hΦch_inj p hw''U (hKseam_sub p hwL_K)
      (hE''.symm.trans (by rw [hw'Eq, hsm_inv]))
    have hw'1 : w' 1 = swFinalGroupA4CenterZ1 Sel p := by rw [← h1'', hw''_eq]; simp [wL, s1bpA3Lhi, euc2ProdToEuc4]
    have hw'3 : w' 3 = 0 := by rw [← h3'', hw''_eq]; simp [wL, s1bpA3Lhi, euc2ProdToEuc4]
    obtain ⟨q_r, hqrEq⟩ := (hΦch_graphIn p w' (by linarith [hw'K.1]) hw'1 hw'K.2.2.1 hw'K.2.2.2.1 hw'3).1
    have hqr_col : G.r_col y ≤ ‖q_r.1‖ := by
      by_contra hlt; push Not at hlt
      exact Set.disjoint_left.mp (hInner p y) (subset_closure (hΦch_img p ▸ ⟨w', hKseam_sub p hw'K, rfl⟩))
        ⟨q_r, by change ‖q_r.1‖ ≤ r_turn y; linarith [(hr_turn y).1], hqrEq⟩
    have hRoute_g : Φ_route p (g_w w) = Φ_ch p w' := by
      rw [hw'Eq]; change Φ_route p ((Φ_route p).symm ((Φ_seam p).symm (F (euc2ProdToEuc4 (0, w))))) = _
      exact (Φ_route p).toHomeomorph.apply_symm_apply _
    rcases hCoreInv p (g_w w) (by rw [hRoute_g]; exact ⟨q_r, hqr_col, hqrEq⟩) with ⟨q_w, hqw_ge, hqwEq⟩ | ⟨q_w, ⟨s, hs, hdist⟩, hqwEq⟩
    · have hqw_lt : ‖q_w.1 - v₀.1‖ < δ := by by_contra hge; push Not at hge; exact hwNot ⟨q_w, ⟨hge, Or.inl hqw_ge⟩, hqwEq⟩
      exact ⟨q_w.1, hqw_lt, hqwEq.symm.trans (discCoreMap4D_eq_core (G.C y).disc q_w).symm⟩
    · have hqw_lt : ‖q_w.1 - v₀.1‖ < δ := by
        by_contra hge; push Not at hge; exact hwNot ⟨q_w, ⟨hge, Or.inr ⟨(q_w, s), ⟨hs, hdist.le⟩, rfl⟩⟩, hqwEq⟩
      exact ⟨q_w.1, hqw_lt, hqwEq.symm.trans (discCoreMap4D_eq_core (G.C y).disc q_w).symm⟩
  have hSheet := s1pssB2_hSheet_of_invCore (G.C y) v₀ hv0_lt1 Φ_pre Metric.isOpen_ball
    (Metric.mem_ball_self (by norm_num)) hF_cd hF_bij hHit_v0 hInvCore
  have hTransv := s1pssB1_hTransv_of_partner_transv P.orient (G.C p.1) (G.C y) p.2.1 v₀
    (Sel.partner_hit p.1 p.2) (Sel.partner_transv p.1 p.2) Φ_pre Metric.isOpen_ball
    (Metric.mem_ball_self (by norm_num)) hF_cd hF_bij hF_inj (hHitF p) hSheet
  have hCore_inj : Set.InjOn (G.C p.1).disc.core {u' : ClosedD2 | ‖u'.1 - p.2.1.1‖ ≤ a xOf iOf} := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have hp2 : (swFinalGroupF_puncEquiv Sel xOf iOf).1.1 = p.2.1.1 := by simp [iOf]
    by_cases h1 : u₁ = p.2.1
    · by_cases h2 : u₂ = p.2.1
      · exact h1.trans h2.symm
      · exact (hIso xOf iOf u₂ (norm_pos_iff.mpr (sub_ne_zero.mpr fun h => h2 (Subtype.ext (hp2 ▸ h))))
          (by rw [hp2]; exact hu₂) p.1 u₁ hEq.symm).2
    · exact ((hIso xOf iOf u₁ (norm_pos_iff.mpr (sub_ne_zero.mpr fun h => h1 (Subtype.ext (hp2 ▸ h))))
        (by rw [hp2]; exact hu₁) p.1 u₂ hEq).2).symm
  obtain ⟨τ_u, σ_n, Φ_flat, d_g0, hdg0, hFl_out, hFl_germ, hFl_core⟩ :=
    s1pf_sigmaPreserving_flat_germ (G.C p.1) p.2.1 Φ_pre Metric.isOpen_ball hF_cd hF_bij hF_inj
      (by norm_num : (0 : ℝ) < 1 / 32) (ha0 xOf iOf) (Metric.closedBall_subset_ball (by norm_num))
      (hHitF p) hCore_inj hTransv
  refine ⟨τ_u, σ_n, Φ_flat, min d_g0 (1 / 32), lt_min hdg0 (by norm_num), min_le_right _ _, hFl_out, ?_, hFl_core⟩
  intro z hz s_u z_u
  rw [hFl_germ z (Metric.ball_subset_ball (min_le_left d_g0 (1 / 32)) hz)]; congr 1
  have hfc (i : Fin 4) (x : Euc4) (k : Fin 4) : (flipCoord4 i x) k = if k = i then -x k else x k := rfl
  ext k; fin_cases k <;> cases τ_u <;> cases σ_n <;>
    simp [z_u, s_u, cdxAstraV3B_normalFlip, cdxAstraV3B_coordinateFlip, hfc]

/-- Proves `hPre_noCore` for all `0 < ‖u' - p‖ ≤ a x i` and `1 + δ_lo p ≤ w 2 ≤ 45/32`. -/
theorem s1pssC1_pre_noCore
    {Sel : Extra05EPunctureSelection G}
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {a : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ}
    {d : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Euc 2}
    {t_max s_ring d_ch δ_lo : S2BPuncIdx Sel → ℝ}
    {r_turn r_self : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ}
    {Φ_sub Φ_ch : S2BPuncIdx Sel → Euc4 → M}
    {Φ_route Φ_seam Φ_flat : S2BPuncIdx Sel → SmoothDiffeo4D M}
    (ha0 : ∀ x i, 0 < a x i)
    (ha_R : ∀ x i, ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a x i < R_src x)
    (ha_led : ∀ x i, a x i ≤ d_ch ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ / 4)
    (hIso : ∀ x (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
      0 < ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ →
      ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ ≤ a x i →
      ∀ (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (q : ClosedD2),
        (G.C x.1).disc.core u' = (G.C z).disc.core q → z = x.1 ∧ q = u')
    (hdch0 : ∀ p, 0 < d_ch p)
    (hdch : ∀ p, (Sel.partner p.1 p.2).1 = p.1 → ∀ s ∈ Set.Icc (0 : ℝ) (s_ring p),
      d_ch p ≤ ‖((Sel.partner p.1 p.2).2.1 + (s * t_max p) • d (Sel.partner p.1 p.2).1) - p.2.1.1‖)
    (hr_turn : ∀ i, G.r_col i < r_turn i ∧ r_turn i < 1)
    (hrself_ge : ∀ x : SwFinalGroupFPosIdx Sel, R_src x ≤ r_self x.1)
    (hδ_lo : ∀ p, 0 < δ_lo p ∧ δ_lo p ≤ 1 / 32)
    (hΦch_cd : ∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_ch p) swFinalGroupA4Usub)
    (hΦch_bij : ∀ p, ∀ z ∈ swFinalGroupA4Usub, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_ch p z) ∘ Φ_ch p) z))
    (hΦch_inj : ∀ p, Set.InjOn (Φ_ch p) swFinalGroupA4Usub)
    (hΦch_img : ∀ p, Φ_ch p '' swFinalGroupA4Usub = Φ_sub p '' swFinalGroupA4Usub)
    (hΦch_graphIn : ∀ p (w : Euc4), |w 0| ≤ 1 / 8 → w 1 = swFinalGroupA4CenterZ1 Sel p →
      1 + δ_lo p ≤ w 2 → w 2 ≤ 45 / 32 → w 3 = 0 →
      Φ_ch p w ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core ∧ Φ_ch p w ∉ v6StepDKbB Qv)
    (hInner : ∀ q i, Disjoint (closure (Φ_sub q '' swFinalGroupA4Usub))
      ((G.C i).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_turn i}))
    (hCoreInv : ∀ p (x : M), Φ_route p x ∈ (G.C (Sel.partner p.1 p.2).1).disc.core '' {q : ClosedD2 | G.r_col (Sel.partner p.1 p.2).1 ≤ ‖q.1‖} →
      x ∈ (G.C (Sel.partner p.1 p.2).1).disc.core '' {q : ClosedD2 | r_self (Sel.partner p.1 p.2).1 ≤ ‖q.1‖} ∨
      x ∈ (G.C (Sel.partner p.1 p.2).1).disc.core '' {q : ClosedD2 | ∃ s ∈ Set.Icc (0 : ℝ) (s_ring p),
        dist q.1 ((Sel.partner p.1 p.2).2.1 + (s * t_max p) • d (Sel.partner p.1 p.2).1) < d_ch p / 4})
    (hCoreAll : ∀ p, (Sel.partner p.1 p.2).1 ≠ p.1 →
      ∀ x : M, Φ_route p x ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core →
        x ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core)
    (hKseam_sub : ∀ p, {w : Euc4 | |w 0| ≤ 1 / 2048 ∧ |w 1 - swFinalGroupA4CenterZ1 Sel p| ≤ 1 / 2048 ∧
      1 + δ_lo p ≤ w 2 ∧ w 2 ≤ 45 / 32 ∧ |w 3| ≤ 1 / 2048} ⊆ swFinalGroupA4Usub)
    (hSeam_out : ∀ p y', y' ∉ Φ_ch p '' {w : Euc4 | |w 0| ≤ 1 / 2048 ∧ |w 1 - swFinalGroupA4CenterZ1 Sel p| ≤ 1 / 2048 ∧
      1 + δ_lo p ≤ w 2 ∧ w 2 ≤ 45 / 32 ∧ |w 3| ≤ 1 / 2048} → Φ_seam p y' = y')
    (hSeam_coord : ∀ p, ∀ w ∈ swFinalGroupA4Usub, ∃ w' ∈ swFinalGroupA4Usub,
      Φ_seam p (Φ_ch p w) = Φ_ch p w' ∧ w' 1 = w 1 ∧ w' 3 = w 3 ∧
      (w ∈ {w : Euc4 | |w 0| ≤ 1 / 2048 ∧ |w 1 - swFinalGroupA4CenterZ1 Sel p| ≤ 1 / 2048 ∧
        1 + δ_lo p ≤ w 2 ∧ w 2 ≤ 45 / 32 ∧ |w 3| ≤ 1 / 2048} →
       w' ∈ {w : Euc4 | |w 0| ≤ 1 / 2048 ∧ |w 1 - swFinalGroupA4CenterZ1 Sel p| ≤ 1 / 2048 ∧
        1 + δ_lo p ≤ w 2 ∧ w 2 ≤ 45 / 32 ∧ |w 3| ≤ 1 / 2048}))
    (hFlat_out : ∀ p y', y' ∉ (Φ_ch p ∘ s1bpA3Lhi (swFinalGroupA4CenterZ1 Sel p)) '' Metric.ball (0 : Euc4) (1 / 32) → Φ_flat p y' = y')
    (hFlat_core : ∀ p (u' : ClosedD2),
      let xOf : SwFinalGroupFPosIdx Sel := ⟨p.1, Finset.ne_empty_of_mem p.2.2⟩
      let iOf : Fin (swFinalGroupF_n Sel xOf) := (swFinalGroupF_puncEquiv Sel xOf).symm p.2
      ‖u'.1 - p.2.1.1‖ ≤ a xOf iOf → u' ≠ p.2.1 →
      ((Φ_route p).trans (Φ_seam p)) ((G.C p.1).disc.core u') ∉
        (Φ_ch p ∘ s1bpA3Lhi (swFinalGroupA4CenterZ1 Sel p)) '' {z ∈ Metric.ball (0 : Euc4) (1 / 32) | z 0 = 0 ∧ z 1 = 0} →
      (((Φ_route p).trans (Φ_seam p)).trans (Φ_flat p)) ((G.C p.1).disc.core u') ∉
        (Φ_ch p ∘ s1bpA3Lhi (swFinalGroupA4CenterZ1 Sel p)) '' {z ∈ Metric.ball (0 : Euc4) (1 / 32) | z 0 = 0 ∧ z 1 = 0})
    (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2)
    (hpos : 0 < ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖)
    (hle : ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ ≤ a x i)
    (w : Euc4) (hwU : w ∈ swFinalGroupA4Usub) (hw0 : |w 0| ≤ 1 / 8)
    (hw2_lo : 1 + δ_lo ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ ≤ w 2) (hw2_hi : w 2 ≤ 45 / 32)
    (hEq : Φ_flat ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
      (((Φ_route ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩).trans (Φ_seam ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩))
        ((G.C x.1).disc.core u')) = Φ_ch ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ w) :
    ¬(w 1 = swFinalGroupA4CenterZ1 Sel ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ ∧ w 3 = 0) := by
  let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
  let y := (Sel.partner p.1 p.2).1
  let Φ_pre := (Φ_route p).trans (Φ_seam p)
  have hc1_bd : |swFinalGroupA4CenterZ1 Sel p| ≤ 57 / 200 := by unfold swFinalGroupA4CenterZ1; split_ifs <;> norm_num
  rintro ⟨hw1, hw3⟩
  have hpre_axis : ∃ w₁ ∈ swFinalGroupA4Usub, |w₁ 0| ≤ 1 / 8 ∧ w₁ 1 = swFinalGroupA4CenterZ1 Sel p ∧
      1 + δ_lo p ≤ w₁ 2 ∧ w₁ 2 ≤ 45 / 32 ∧ w₁ 3 = 0 ∧ Φ_pre ((G.C x.1).disc.core u') = Φ_ch p w₁ := by
    by_cases hfl : Φ_pre ((G.C x.1).disc.core u') ∈
        (Φ_ch p ∘ s1bpA3Lhi (swFinalGroupA4CenterZ1 Sel p)) '' Metric.ball (0 : Euc4) (1 / 32)
    · have hnot_ax : ¬(Φ_pre ((G.C x.1).disc.core u') ∉
          (Φ_ch p ∘ s1bpA3Lhi (swFinalGroupA4CenterZ1 Sel p)) '' {z ∈ Metric.ball (0 : Euc4) (1 / 32) | z 0 = 0 ∧ z 1 = 0}) := by
        intro hnot
        have hfl_in : Φ_flat p (Φ_pre ((G.C x.1).disc.core u')) ∈
            (Φ_ch p ∘ s1bpA3Lhi (swFinalGroupA4CenterZ1 Sel p)) '' Metric.ball (0 : Euc4) (1 / 32) := by
          by_contra hno
          have hEqf : Φ_flat p (Φ_flat p (Φ_pre ((G.C x.1).disc.core u'))) =
              Φ_flat p (Φ_pre ((G.C x.1).disc.core u')) := hFlat_out p _ hno
          exact hno (((Φ_flat p).toHomeomorph.injective hEqf).symm ▸ hfl)
        rcases hfl_in with ⟨z, hzB, hzEq⟩
        have hwL := hΦch_inj p ((s1bp_a3_frontChart_props hc1_bd (hΦch_cd p) (hΦch_bij p) (hΦch_inj p)).2.2.2
          (Metric.ball_subset_ball (by norm_num) hzB)) hwU (hzEq.trans hEq)
        have hz0 : z 0 = 0 := by have := congrArg (fun v : Euc4 => v 1) hwL; simp [s1bpA3Lhi, hw1] at this; linarith
        have hz1 : z 1 = 0 := by have := congrArg (fun v : Euc4 => v 3) hwL; simp [s1bpA3Lhi, hw3] at this; linarith
        have hne_u : u' ≠ p.2.1 := fun h => by rw [h, sub_self, norm_zero] at hpos; exact lt_irrefl 0 hpos
        have hle' : ‖u'.1 - p.2.1.1‖ ≤ a ⟨p.1, Finset.ne_empty_of_mem p.2.2⟩ ((swFinalGroupF_puncEquiv Sel _).symm p.2) := by
          simpa [p] using hle
        exact hFlat_core p u' hle' hne_u hnot ⟨z, ⟨hzB, hz0, hz1⟩, hzEq⟩
      push Not at hnot_ax
      rcases hnot_ax with ⟨z, ⟨hzB, hz0, hz1⟩, hzEq⟩
      have hc (k : Fin 4) : |z k| < 1 / 32 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z k).trans_lt (mem_ball_zero_iff.mp hzB)
      exact ⟨s1bpA3Lhi _ z, (s1bp_a3_frontChart_props hc1_bd (hΦch_cd p) (hΦch_bij p) (hΦch_inj p)).2.2.2
        (Metric.ball_subset_ball (by norm_num) hzB), by change |z 2| ≤ 1 / 8; linarith [hc 2],
        by simp [s1bpA3Lhi, hz0], by change 1 + δ_lo p ≤ 11 / 8 + (1 / 512 : ℝ) * z 3; linarith [(hδ_lo p).2, (abs_lt.mp (hc 3)).1],
        by change 11 / 8 + (1 / 512 : ℝ) * z 3 ≤ 45 / 32; linarith [(abs_lt.mp (hc 3)).2], by simp [s1bpA3Lhi, hz1], hzEq.symm⟩
    · rw [hFlat_out p _ hfl] at hEq; exact ⟨w, hwU, hw0, hw1, hw2_lo, hw2_hi, hw3, hEq⟩
  obtain ⟨w₁, hw₁U, hw₁0, hw₁1, hw₁2_lo, hw₁2_hi, hw₁3, hPreEq⟩ := hpre_axis
  have hrt_axis : ∃ w₂ ∈ swFinalGroupA4Usub, |w₂ 0| ≤ 1 / 8 ∧ w₂ 1 = swFinalGroupA4CenterZ1 Sel p ∧
      1 + δ_lo p ≤ w₂ 2 ∧ w₂ 2 ≤ 45 / 32 ∧ w₂ 3 = 0 ∧ Φ_route p ((G.C x.1).disc.core u') = Φ_ch p w₂ := by
    by_cases hsm : Φ_route p ((G.C x.1).disc.core u') ∈
        Φ_ch p '' {w : Euc4 | |w 0| ≤ 1 / 2048 ∧ |w 1 - swFinalGroupA4CenterZ1 Sel p| ≤ 1 / 2048 ∧
          1 + δ_lo p ≤ w 2 ∧ w 2 ≤ 45 / 32 ∧ |w 3| ≤ 1 / 2048}
    · rcases hsm with ⟨w₂, hw₂K, hw₂Eq⟩
      obtain ⟨w', hw'U, hE', h1', h3', _⟩ := hSeam_coord p w₂ (hKseam_sub p hw₂K)
      have hw'eq : w' = w₁ := hΦch_inj p hw'U hw₁U (hE'.symm.trans (by rw [hw₂Eq]; exact hPreEq))
      exact ⟨w₂, hKseam_sub p hw₂K, by linarith [hw₂K.1], by rw [← h1', hw'eq, hw₁1],
        hw₂K.2.2.1, hw₂K.2.2.2.1, by rw [← h3', hw'eq, hw₁3], hw₂Eq.symm⟩
    · rw [show Φ_pre ((G.C x.1).disc.core u') = Φ_seam p (Φ_route p ((G.C x.1).disc.core u')) from rfl,
        hSeam_out p _ hsm] at hPreEq
      exact ⟨w₁, hw₁U, hw₁0, hw₁1, hw₁2_lo, hw₁2_hi, hw₁3, hPreEq⟩
  obtain ⟨w₂, hw₂U, hw₂0, hw₂1, hw₂2_lo, hw₂2_hi, hw₂3, hRtEq⟩ := hrt_axis
  obtain ⟨q_r, hqrEq⟩ := (hΦch_graphIn p w₂ hw₂0 hw₂1 hw₂2_lo hw₂2_hi hw₂3).1
  have hqr_col : G.r_col y ≤ ‖q_r.1‖ := by
    by_contra hlt; push Not at hlt
    exact Set.disjoint_left.mp (hInner p y) (subset_closure (hΦch_img p ▸ ⟨w₂, hw₂U, rfl⟩))
      ⟨q_r, by change ‖q_r.1‖ ≤ r_turn y; linarith [(hr_turn y).1], hqrEq⟩
  have hmem : Φ_route p ((G.C x.1).disc.core u') ∈ (G.C y).disc.core '' {q : ClosedD2 | G.r_col y ≤ ‖q.1‖} :=
    ⟨q_r, hqr_col, hqrEq.trans hRtEq.symm⟩
  by_cases hS : y = p.1
  · rcases hCoreInv p ((G.C x.1).disc.core u') hmem with ⟨q, hq_ge, hqEq⟩ | ⟨q, ⟨s, hs, hdist⟩, hqEq⟩
    · obtain ⟨_, hqu⟩ := hIso x i u' hpos hle y q hqEq.symm
      have hu_lt : ‖u'.1‖ < R_src x := by
        have htri := norm_add_le (u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1) (swFinalGroupF_puncEquiv Sel x i).1.1
        rw [sub_add_cancel] at htri; linarith [ha_R x i, ha0 x i]
      have hge : R_src x ≤ r_self p.1 := hrself_ge x
      have hq_ge' : r_self y ≤ ‖u'.1‖ := hqu ▸ hq_ge
      rw [← hS] at hge; linarith
    · obtain ⟨_, hqu⟩ := hIso x i u' hpos hle y q hqEq.symm
      have hd_ge := hdch p hS s hs
      rw [hqu, dist_eq_norm, norm_sub_rev] at hdist
      have htri := norm_sub_le_norm_sub_add_norm_sub ((Sel.partner p.1 p.2).2.1 + (s * t_max p) • d y)
        u'.1 (swFinalGroupF_puncEquiv Sel x i).1.1
      linarith [ha_led x i, hdch0 p]
  · obtain ⟨q, hqEq⟩ := hCoreAll p hS _ (Set.image_subset_range _ _ hmem)
    exact hS (hIso x i u' hpos hle y q hqEq.symm).1

end PreSlideSeamC1

#print axioms Poincare4DModern.Core.s1pssC1_flatGerm_of_preSlideSeam
#print axioms Poincare4DModern.Core.s1pssC1_pre_noCore

end Poincare4DModern.Core
