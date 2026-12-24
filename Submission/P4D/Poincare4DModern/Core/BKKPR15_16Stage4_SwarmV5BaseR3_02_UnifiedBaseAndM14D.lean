import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5BaseR3_02A_UnifiedSpec4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm V5 Base R3 — Module 02: Unconditional BASE + M1 Closure & Final M2+M3→M4 Bridge

Unconditionally constructs BOTH `fb : SwarmV5FinalBase η_fill P A` AND `pre : SwarmV5FinalM1Pre fb`
directly from:
- Module 1 (`swarmV5BaseR3_exists_fineStage3QNF`),
- `#20 v4`'s `Part6A3_UnifiedFourTubing4D` (`swarmW09C_exists_unifiedFourTubing` +
  `swarmW09C_build_auxSymSpheres`),
and immediately closes Frontier #2's M4 master theorem with **ZERO BASE or M1 hypothesis remaining**:
only strictly-linear `SwarmV5FinalM2Hyp` + `SwarmV5FinalM3Hyp` remain to prove literal
`Poincare4DModern.Core.P1AWhitneyCompletionHyp_v5_canon`!

## Main Declarations (Gated Flagship Theorems #2 & #3)
- `swarmV5Final_exists_base_and_m1`
- `swarmV5Final_m4_p1aWhitneyCompletionHyp_v5_canon_of_M2_M3`

All results use only standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section UnifiedBaseAndM1Closure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma swarmV5Final_symFlatMerA_half_not_rib (p : StandardHandle)
    (hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2) :
    symFlatMeridianA swarmW09CSymEtaM p ∉ swarmW09CSymRibUnivBox := by
  intro hmem
  have h0_le : (symFlatMeridianA swarmW09CSymEtaM p) 0 ≤ -(5 / 64 : ℝ) := by
    rcases hmem.2 with ⟨h0, _⟩ | ⟨_, h0⟩ <;> linarith
  have h0_eq : (symFlatMeridianA swarmW09CSymEtaM p) 0 = (1 / 8 : ℝ) * (p.1 : Euc 2) 0 := by
    rw [← swarmW09C_symFlatMerAExt_handle]; rfl
  have hp0 : |(p.1 : Euc 2) 0| ≤ 1 / 2 :=
    (show |(p.1 : Euc 2) 0| ≤ ‖(p.1 : Euc 2)‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p.1 : Euc 2) 0).trans hp
  have hlo := (abs_le.mp hp0).1
  linarith

private lemma swarmV5Final_symFlatMerB_half_not_rib (p : StandardHandle)
    (hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2) :
    symFlatMeridianB swarmW09CSymEtaM p ∉ swarmW09CSymRibUnivBox := by
  intro hmem
  have h2_le : (symFlatMeridianB swarmW09CSymEtaM p) 2 ≤ -(5 / 64 : ℝ) := by
    rcases hmem.2 with ⟨_, h2⟩ | ⟨h2, _⟩ <;> linarith
  have h2_eq : (symFlatMeridianB swarmW09CSymEtaM p) 2 = (1 / 8 : ℝ) * (p.1 : Euc 2) 0 := by
    rw [← swarmW09C_symFlatMerBExt_handle]; rfl
  have hp0 : |(p.1 : Euc 2) 0| ≤ 1 / 2 :=
    (show |(p.1 : Euc 2) 0| ≤ ‖(p.1 : Euc 2)‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p.1 : Euc 2) 0).trans hp
  have hlo := (abs_le.mp hp0).1
  linarith

private lemma swarmV5Final_symRibBoxes_subset_univ :
    symRibBoxB ∪ symRibBoxA ⊆ swarmW09CSymRibUnivBox := by
  rintro z (⟨hn, h0, h2, _⟩ | ⟨hn, h2, h0, _⟩)
  · exact ⟨mem_closedBall_zero_iff.mpr hn, Or.inl ⟨by linarith, by linarith⟩⟩
  · exact ⟨mem_closedBall_zero_iff.mpr hn, Or.inr ⟨by linarith, by linarith⟩⟩

private lemma swarmV5Final_symNeckSet_subset_coreUniv {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) :
    symNeckSet ε ⊆ swarmW09CSymCoreUnivBox := by
  rintro _ ⟨q, ⟨hB, hA⟩, rfl⟩
  change symCore ε q.1 ∈ swarmW09CSymCoreUnivBox
  have h0 : symCore ε q.1 = symModel ε 0 (q.1, 0) := by rw [symModel_zero]
  rw [h0]
  exact swarmW09C_symModel_mem_symCoreUnivBox hε0 hε1 le_rfl (by norm_num) q
    (by linarith) (by linarith) (by simp)

omit [SecondCountableTopology M] in
private lemma swarmV5Final_finite_disc_pair_hits
    (orient : SmoothOrientation4D M)
    {b₁ b₂ : FramedDiskBoundary M K}
    (D₁ : CInfFramedDisc b₁) (D₂ : CInfFramedDisc b₂)
    (hD₁_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D₁.extMap (handleToEuc4 p)) ∘ D₁.extMap) (handleToEuc4 p)))
    (hint : ∀ x y : ClosedD2, D₁.core x = D₂.core y → ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1)
    (htr : ∀ x y : ClosedD2, IsManifoldTransverseAt 4 (discCoreMap4D D₁) (discCoreMap4D D₂) x.1 y.1) :
    {p : ClosedD2 × ClosedD2 | D₁.core p.1 = D₂.core p.2}.Finite :=
  (disc_pert_transverse_stability_disc orient orient.chartSign_locallyConstant
    D₁ hD₁_bij D₂ hint (fun x y hEq =>
      (manifoldTransverseSign4D_ne_zero_iff_transverse orient
        (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr (htr x y))).1

omit [SecondCountableTopology M] in
private lemma swarmV5Final_finite_disc_self_hits
    (orient : SmoothOrientation4D M)
    {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hint : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1)
    (htr : ∀ x y : ClosedD2, x ≠ y → IsManifoldTransverseAt 4 (discCoreMap4D D) (discCoreMap4D D) x.1 y.1) :
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2}.Finite :=
  (disc_pert_transverse_stability_self orient orient.chartSign_locallyConstant
    D hD_bij hint (fun x y hne hEq =>
      (manifoldTransverseSign4D_ne_zero_iff_transverse orient
        (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr (htr x y hne))).1

set_option maxHeartbeats 1600000 in
/-- **Flagship Theorem #2 (Module 2)**: Unconditional joint existence of BOTH
`fb : SwarmV5FinalBase η_fill P A` AND `SwarmV5FinalM1Pre fb` directly from Module 1
(`swarmV5BaseR3_exists_fineStage3QNF`) and `Part6A3_UnifiedFourTubing4D`! -/
theorem swarmV5Final_exists_base_and_m1 :
    ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
      (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))),
      ∃ fb : SwarmV5FinalBase η_fill P A, Nonempty (SwarmV5FinalM1Pre fb) := by
  classical
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨FQ⟩ := swarmV5BaseR3_exists_fineStage3QNF η_fill P A
  let QNF := FQ.Q
  let B := QNF.B
  let S3 := B.S3
  let S := S3.S
  let pkg := S3.pkg
  obtain ⟨T⟩ := swarmW09C_exists_unifiedFourTubing QNF
  let δ := stage4PieceRadius_A3 η_fill
  have hfine1 : ∀ t, p1aFineStage3Radius δ t ≤ chainControlRadius δ 3 (by omega) t :=
    swarmV5Seal_p1aFineStage3_le_chain3 δ
  have hfine2 : ∀ t, p1aFineStage3Radius δ t ≤
      chainControlRadius (chainControlRadius δ 3 (by omega)) 3 (by omega) t :=
    swarmV5Seal_p1aFineStage3_le_chain3_chain3 δ
  have hfine0 : ∀ t, p1aFineStage3Radius δ t ≤ δ t := fun t =>
    (hfine1 t).trans (chainControlRadius_le_self δ (by omega) t)
  have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
  have hU_sub_env : ∀ k : S.κ,
      (pkg.lift k).model.toThickened.thickening ∪
        Set.range (T.M_tubed (k, 0)).framing ∪ Set.range (T.M_tubed (k, 1)).framing ⊆ T.env k := by
    rintro k m ((hb | hA) | hB)
    · exact T.chart_sub_env k (pkg.body_and_puncture_subset_imgBall k (Or.inl hb))
    · exact T.tubed_sub_env (k, 0) hA
    · exact T.tubed_sub_env (k, 1) hB
  let U : SwarmV5FinalMeridianTubing B := {
    meridianA_raw := fun k => T.M_raw (k, 0)
    meridianB_raw := fun k => T.M_raw (k, 1)
    meridianA_raw_core_eq := fun k => T.raw_core_eq (k, 0)
    meridianB_raw_core_eq := fun k => T.raw_core_eq (k, 1)
    meridianA_tubed := fun k => T.M_tubed (k, 0)
    meridianB_tubed := fun k => T.M_tubed (k, 1)
    offA := fun k => T.off (k, 0)
    offB := fun k => T.off (k, 1)
    offA_ne := fun k => T.off_ne (k, 0)
    offB_ne := fun k => T.off_ne (k, 1)
    gA := fun k => T.g_clear (k, 0)
    gB := fun k => T.g_clear (k, 1)
    gA_core_rng := fun k => T.g_core_rng (k, 0)
    gB_core_rng := fun k => T.g_core_rng (k, 1)
    meridianA_dual_prep := fun k => T.prep (k, 0)
    meridianB_dual_prep := fun k => T.prep (k, 1)
    meridianA_tubed_clear := fun k => T.clear_obs (k, 0)
    meridianB_tubed_clear := fun k => T.clear_obs (k, 1)
    meridianA_tubed_bij := fun k => T.bij (k, 0)
    meridianB_tubed_bij := fun k => T.bij (k, 1)
    meridianA_tubed_int_disj_core := fun k => T.mer_int_disj_core k false
    meridianB_tubed_int_disj_core := fun k => T.mer_int_disj_core k true
    meridianA_tubed_outer_eq := fun k p hp => T.outer_eq_316 (k, 0) p (by linarith)
    meridianB_tubed_outer_eq := fun k p hp => T.outer_eq_316 (k, 1) p (by linarith)
    meridianA_tubed_collar_clear := fun k l => T.collar_clear (k, 0) l
    meridianB_tubed_collar_clear := fun k l => T.collar_clear (k, 1) l
    imgBallA := fun k => T.imgBall (k, 0)
    imgBallB := fun k => T.imgBall (k, 1)
    meridianA_tubed_rng_sub := fun k => T.rng_sub (k, 0)
    meridianB_tubed_rng_sub := fun k => T.rng_sub (k, 1)
    imgBallA_whitney_clear := fun k =>
      (T.imgBall_whitney_clear (k, 0)).mono_right (Set.iUnion_mono fun l => (S.whitney l).range_core_subset)
    imgBallB_whitney_clear := fun k =>
      (T.imgBall_whitney_clear (k, 1)).mono_right (Set.iUnion_mono fun l => (S.whitney l).range_core_subset)
    pipe_and_raw_whitney_clear := fun k b =>
      Set.disjoint_iUnion_right.mpr fun l => by
        cases b
        · exact T.mer_raw_pipe_disj_whitney k l false
        · exact T.mer_raw_pipe_disj_whitney k l true
    transverse_small := fun k =>
      (hasControlDiameter_mono_radius hfine0 (T.env_small k)).mono (hU_sub_env k)
    meridianB_small_with_tubNhd := fun k => by
      refine (hasControlDiameter_mono_radius hfine0 (T.env_small k)).mono ?_
      rintro m (hB | ⟨z, ⟨hz2, _⟩, rfl⟩)
      · exact T.tubed_sub_env (k, 1) hB
      · exact T.chart_sub_env k ((pkg.CC.chart k).chart.scaledEmbed_subset_imgBall
          (pkg.CC.chart k).scale_four.le ⟨z, h24 hz2, rfl⟩)
    transverse_lf := T.env_lf.subset hU_sub_env
    added := T.mer_added
    cap_cases := fun k b p => by
      cases b
      · exact T.mer_cap_cases k false p
      · exact T.mer_cap_cases k true p
    added_foreign_body := T.mer_added_foreign_body
    added_puncture := T.mer_added_puncture
    added_outer_meridian := T.mer_added_outer_meridian
    cap_transverse := fun k l b b' x y hne => by
      cases b <;> cases b'
      · exact T.four_transverse (k, 0) (l, 0) x y (fun h => hne (by
          have h1 := congrArg (fun z => z.1.1) h; have h2 := congrArg Prod.snd h
          dsimp only at h1 h2; subst h1; subst h2; rfl))
      · exact T.four_transverse (k, 0) (l, 1) x y (by intro h; have := congrArg (fun z => z.1.2) h; norm_num at this)
      · exact T.four_transverse (k, 1) (l, 0) x y (by intro h; have := congrArg (fun z => z.1.2) h; norm_num at this)
      · exact T.four_transverse (k, 1) (l, 1) x y (fun h => hne (by
          have h1 := congrArg (fun z => z.1.1) h; have h2 := congrArg Prod.snd h
          dsimp only at h1 h2; subst h1; subst h2; rfl))
    distinct_pair_fill := fun k l b b' hne => by
      cases b <;> cases b'
      · exact T.distinct_pair_fill (k, 0) (l, 0) (fun h => hne (Prod.ext (Prod.mk.inj h).1 rfl))
      · exact T.distinct_pair_fill (k, 0) (l, 1) (by intro h; have := congrArg Prod.snd h; norm_num at this)
      · exact T.distinct_pair_fill (k, 1) (l, 0) (by intro h; have := congrArg Prod.snd h; norm_num at this)
      · exact T.distinct_pair_fill (k, 1) (l, 1) (fun h => hne (Prod.ext (Prod.mk.inj h).1 rfl))
    self_pair_fill := fun k b => by
      cases b
      · exact T.self_pair_fill (k, 0)
      · exact T.self_pair_fill (k, 1)
  }
  have hband_dom_of : ∀ p : StandardHandle, (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1) ∈ close2CollarDomain := fun p hp => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [norm_le_one_of_closedD2 p.1]
    · linarith [norm_le_one_of_closedD2 p.2]
  have hraw_model : ∀ (k : S.κ) (b : Bool) (p : StandardHandle),
      pkg.rawMeridianFraming k b p =
        (pkg.CC.chart k).chart.scaledEmbed
          (if b then swarmModelMeridianB.framing p else swarmModelMeridianA.framing p) := by
    intro k b p
    have hL : ∀ (L : SwarmLiftedCliffordModel (pkg.CC.chart k).chart (swarmW05_K_subset_obstacle S)),
        L = pkg.CC.cliffordModel k →
        (if b then L.meridianB.framing p else L.meridianA.framing p) =
          (pkg.CC.chart k).chart.scaledEmbed
            (if b then swarmModelMeridianB.framing p else swarmModelMeridianA.framing p) := by
      rintro L rfl; cases b <;> rfl
    cases b <;> exact hL (pkg.lift k) (pkg.lift_eq_canonical k)
  have hU_avoid_band : ∀ k l (b : Bool),
      Disjoint (Set.range (if b then (U.meridianB_tubed k).framing else (U.meridianA_tubed k).framing))
        ((S.whitney l).framing '' {p : StandardHandle | S3.bandStart l ≤ ‖(p.1 : Euc 2)‖}) := by
    intro k l b
    have hband_eq7 : S3.bandStart l = 7 / 16 := FQ.bandStart_eq l
    rw [hband_eq7, Set.disjoint_left]
    rintro y hyU ⟨p, hp, rfl⟩
    have hp7 : (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := hp
    have hband_col : (S.whitney l).framing p ∈ (B.setup.itemR (B.eκ l)).collarExt '' close2CollarDomain := by
      rw [QNF.hWd_band l p hp7]; exact ⟨_, hband_dom_of p hp7, rfl⟩
    cases b
    · rcases T.rng_sub (k, 0) hyU with (hraw | himg) | hg
      · obtain ⟨q, hq⟩ := hraw
        have hmem_mod : (S.whitney l).framing p ∈
            (B.setup.itemC (B.eκ k)).cornerChart.chart.scaledEmbed '' Set.range swarmModelMeridianA.framing := by
          rw [← B.hchart_eq k]
          exact ⟨_, ⟨q, rfl⟩, (hraw_model k false q).symm.trans hq⟩
        by_cases hkl : k = l
        · subst hkl
          exact Set.disjoint_left.mp (B.setup.hcollar_disj_merA (B.eκ k)) hband_col hmem_mod
        · have hyNk : (S.whitney l).framing p ∈ B.setup.C.F.N (B.eκ k) :=
            ((B.setup.itemC (B.eκ k)).corner_imgBall_sub_N.trans interior_subset)
              ((B.setup.itemC (B.eκ k)).cornerChart.chart.scaledEmbed_subset_imgBall
                (B.setup.itemC (B.eκ k)).cornerChart.scale_four.le
                (Set.image_mono (swarmModelMeridianA_framing_subset_ball2.trans h24) hmem_mod))
          have hyNl : (S.whitney l).framing p ∈ B.setup.C.F.N (B.eκ l) :=
            ((B.setup.itemR (B.eκ l)).collarExt_sub_N.trans interior_subset) hband_col
          exact Set.disjoint_left.mp (B.setup.C.F.N_pw (fun h => hkl (B.eκ.injective h))) hyNk hyNl
      · exact Set.disjoint_left.mp (T.imgBall_whitney_clear (k, 0)) himg (mem_iUnion.mpr ⟨l, p, rfl⟩)
      · exact Set.disjoint_left.mp (T.g_clear_disj_whitney_band (k, 0) l) hg ⟨p, hp7, rfl⟩
    · rcases T.rng_sub (k, 1) hyU with (hraw | himg) | hg
      · obtain ⟨q, hq⟩ := hraw
        have hmem_mod : (S.whitney l).framing p ∈
            (B.setup.itemC (B.eκ k)).cornerChart.chart.scaledEmbed '' Set.range swarmModelMeridianB.framing := by
          rw [← B.hchart_eq k]
          exact ⟨_, ⟨q, rfl⟩, (pkg.rawMeridianB_framing_eq_model k q).symm.trans hq⟩
        by_cases hkl : k = l
        · subst hkl
          exact Set.disjoint_left.mp (B.setup.hcollar_disj_merB (B.eκ k)) hband_col hmem_mod
        · have hyNk : (S.whitney l).framing p ∈ B.setup.C.F.N (B.eκ k) :=
            ((B.setup.itemC (B.eκ k)).corner_imgBall_sub_N.trans interior_subset)
              ((B.setup.itemC (B.eκ k)).cornerChart.chart.scaledEmbed_subset_imgBall
                (B.setup.itemC (B.eκ k)).cornerChart.scale_four.le
                (Set.image_mono (swarmModelMeridianB_framing_subset_ball2.trans h24) hmem_mod))
          have hyNl : (S.whitney l).framing p ∈ B.setup.C.F.N (B.eκ l) :=
            ((B.setup.itemR (B.eκ l)).collarExt_sub_N.trans interior_subset) hband_col
          exact Set.disjoint_left.mp (B.setup.C.F.N_pw (fun h => hkl (B.eκ.injective h))) hyNk hyNl
      · exact Set.disjoint_left.mp (T.imgBall_whitney_clear (k, 1)) himg (mem_iUnion.mpr ⟨l, p, rfl⟩)
      · exact Set.disjoint_left.mp (T.g_clear_disj_whitney_band (k, 1) l) hg ⟨p, hp7, rfl⟩
  have hU_avoid_W_chart : ∀ k l (b : Bool),
      Disjoint (Set.range (if b then (U.meridianB_tubed k).framing else (U.meridianA_tubed k).framing))
        (Set.range (S.whitney l).core ∩ (pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4) := by
    intro k l b
    rw [Set.disjoint_left]
    rintro y hyU ⟨hyW, hyC⟩
    cases b
    · have hnotg : y ∉ Set.range (T.g_clear (k, 0)).framing := fun hg =>
        Set.disjoint_left.mp (T.g_clear_disj_charts (k, 0) l) hg hyC
      exact Set.disjoint_left.mp (T.mer_raw_pipe_disj_whitney k l false) ⟨hyU, hnotg⟩ hyW
    · have hnotg : y ∉ Set.range (T.g_clear (k, 1)).framing := fun hg =>
        Set.disjoint_left.mp (T.g_clear_disj_charts (k, 1) l) hg hyC
      exact Set.disjoint_left.mp (T.mer_raw_pipe_disj_whitney k l true) ⟨hyU, hnotg⟩ hyW
  let fb : SwarmV5FinalBase η_fill P A := {
    FQ := FQ
    U := U
    U_small_fine := fun k =>
      (hasControlDiameter_mono_radius hfine1 (T.env_small k)).mono (hU_sub_env k)
    U_g_disj_charts := fun k l b => by
      cases b
      · exact T.g_clear_disj_charts (k, 0) l
      · exact T.g_clear_disj_charts (k, 1) l
    U_cap_avoid_whitney_band := hU_avoid_band
    U_avoid_whitney_in_chart := hU_avoid_W_chart
  }
  -- Now construct `SwarmV5FinalM1Pre fb` from `T` and `swarmW09C_build_auxSymSpheres`:
  let C_par : S.κ → SmoothChart4D M K := fun k => swarmW09CSymChart35 (pkg.CC.chart k).chart
  have hR_par : ∀ k, 4 * (C_par k).scale < (C_par k).radius := fun k =>
    swarmW09CSymChart35_scale_four (pkg.CC.chart k).scale_four
  have hC_sub_corner : ∀ k, (C_par k).imgBall ⊆ (pkg.CC.chart k).chart.imgBall := fun k => by
    rintro y hy
    simpa [C_par, swarmW09CSymChart35, SmoothChart4D.imgBall] using hy
  have hC_ball2_sub4 : ∀ k, (C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2 ⊆
      (pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
    rintro k _ ⟨z, hz, rfl⟩
    rw [swarmW09CSymChart35_scaledEmbed_eq]
    exact ⟨_, swarmW09C_sym35_mem_closedBall4 hz, rfl⟩
  have hEnv_sub : ∀ k : S.κ,
      Set.range (T.M_tubed (k, 2)).framing ∪ Set.range (T.M_tubed (k, 3)).framing ∪
        (C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2 ⊆ T.env k := by
    rintro k m ((hA | hB) | hC)
    · exact T.tubed_sub_env (k, 2) hA
    · exact T.tubed_sub_env (k, 3) hB
    · exact T.chart_sub_env k ((pkg.CC.chart k).chart.scaledEmbed_subset_imgBall
        (pkg.CC.chart k).scale_four.le (hC_ball2_sub4 k hC))
  -- Choose canonical `x_sym k` from `swarmW09C_sym35_hitPole_unique_whitney`:
  have hx_ex : ∀ k : S.κ, ∃ x_sym : ClosedD2,
      0 < ‖(x_sym : Euc 2)‖ ∧ ‖(x_sym : Euc 2)‖ < 7 / 16 ∧
      (S.whitney k).core x_sym = (C_par k).scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ∧
      (∀ y : ClosedD2, (S.whitney k).core y = (C_par k).scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) → y = x_sym) ∧
      (∀ l : S.κ, (C_par k).scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ≠ pkg.q l) ∧
      (∀ ε : ℝ, IsManifoldTransverseAt 4 (discCoreMap4D (S.whitney k))
        (fun v : Euc 2 => (C_par k).scaledEmbed (symCore ε (sphereReflectTo symHitPole (sphereS2HemispherePlus v))))
        x_sym.1 0) := fun k => swarmW09C_sym35_hitPole_unique_whitney QNF k
  choose x_sym hx_pos hx_lt hx_hit hx_uniq hx_neq hx_tr using hx_ex
  have hρ_lt : ∀ kt, 1 / 2 * ((3 / 8 : ℝ) * T.ρ_s kt) < 1 / 2 := fun kt => by
    linarith [T.ρ_pos kt, T.ρ_lt_half kt]
  have hρ_sq : ∀ kt (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * T.ρ_s kt) →
      ‖(u : Euc 2)‖ ^ 2 < 1 / 2 := fun kt u hu => by
    have hlt : ‖(u : Euc 2)‖ < 1 / 2 := lt_of_le_of_lt hu (hρ_lt kt)
    nlinarith [norm_nonneg (u : Euc 2)]
  -- Internal bad-point sets `M_bad k side` (finite, strictly inside `{‖u‖ < 1/2}`):
  let M_bad : S.κ → Bool → Set (Euc 2) := fun k side =>
    {u : Euc 2 | ∃ x : ClosedD2, x.1 = u ∧
      ((∃ y : ClosedD2, y ≠ x ∧
          (T.M_tubed (k, if side then 3 else 2)).core x = (T.M_tubed (k, if side then 3 else 2)).core y) ∨
       (∃ (l : S.κ) (s' : Bool) (y : ClosedD2), (k, side) ≠ (l, s') ∧
          (T.M_tubed (k, if side then 3 else 2)).core x = (T.M_tubed (l, if s' then 3 else 2)).core y))}
  have hM_bad_fin : ∀ k side, (M_bad k side).Finite := by
    intro k side
    let kt : S.κ × Fin 4 := (k, if side then 3 else 2)
    have hself_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (T.M_tubed kt).core p.1 = (T.M_tubed kt).core p.2}.Finite :=
      swarmV5Final_finite_disc_self_hits P.orient (T.M_tubed kt) (T.bij kt)
        (fun x y hne hEq => by
          obtain ⟨hx, hy⟩ := T.only_in_self kt x y hne hEq
          exact ⟨lt_trans (lt_of_le_of_lt hx (hρ_lt kt)) (by norm_num),
                 lt_trans (lt_of_le_of_lt hy (hρ_lt kt)) (by norm_num)⟩)
        (fun x y hne => T.four_transverse kt kt x y (fun h => hne (Prod.mk.inj h).2))
    have hnear_fin : {l : S.κ | (T.env l ∩ Set.range (T.M_tubed kt).core).Nonempty}.Finite :=
      T.env_lf.finite_nonempty_inter_compact (isCompact_range (T.M_tubed kt).core.continuous)
    have hpair_fin : ∀ (l : S.κ) (s' : Bool), (k, side) ≠ (l, s') →
        {p : ClosedD2 × ClosedD2 | (T.M_tubed kt).core p.1 = (T.M_tubed (l, if s' then 3 else 2)).core p.2}.Finite := by
      intro l s' hne
      have hkt_ne : kt ≠ (l, if s' then 3 else 2) := fun h => hne (by
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        dsimp only [kt] at h1 h2; subst h1
        cases side <;> cases s' <;> simp at h2 ⊢)
      exact swarmV5Final_finite_disc_pair_hits P.orient (T.M_tubed kt) (T.M_tubed (l, if s' then 3 else 2))
        (T.bij kt)
        (fun x y hEq => by
          obtain ⟨hx, hy⟩ := T.only_in_ne kt _ hkt_ne x y hEq
          exact ⟨lt_trans (lt_of_le_of_lt hx (hρ_lt kt)) (by norm_num),
                 lt_trans (lt_of_le_of_lt hy (hρ_lt _)) (by norm_num)⟩)
        (fun x y => T.four_transverse kt _ x y (fun h => hkt_ne (Prod.mk.inj h).1))
    let S_self : Set (Euc 2) := (fun p : ClosedD2 × ClosedD2 => p.1.1) ''
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (T.M_tubed kt).core p.1 = (T.M_tubed kt).core p.2}
    let S_cross : Set (Euc 2) := ⋃ l ∈ hnear_fin.toFinset, ⋃ s' : Bool,
      if h : (k, side) ≠ (l, s') then
        (fun p : ClosedD2 × ClosedD2 => p.1.1) ''
          {p : ClosedD2 × ClosedD2 | (T.M_tubed kt).core p.1 = (T.M_tubed (l, if s' then 3 else 2)).core p.2}
      else ∅
    have hScross_fin : S_cross.Finite :=
      (Finset.finite_toSet _).biUnion fun l _ => Set.finite_iUnion fun s' => by
        by_cases h : (k, side) = (l, s')
        · simp [h]
        · simp only [ne_eq, h, not_false_eq_true, ↓reduceDIte]
          exact (hpair_fin l s' h).image _
    refine ((hself_fin.image (fun p : ClosedD2 × ClosedD2 => p.1.1)).union hScross_fin).subset ?_
    rintro u ⟨x, rfl, ⟨y, hyx, hEq⟩ | ⟨l, s', y, hne, hEq⟩⟩
    · exact Or.inl ⟨(x, y), ⟨hyx.symm, hEq⟩, rfl⟩
    · refine Or.inr (mem_iUnion₂.mpr ⟨l, hnear_fin.mem_toFinset.mpr ?_,
        mem_iUnion.mpr ⟨s', ?_⟩⟩)
      · refine ⟨(T.M_tubed kt).core x, ?_, ⟨x, rfl⟩⟩
        rw [hEq]
        exact T.tubed_sub_env (l, if s' then 3 else 2) ((T.M_tubed _).range_core_subset ⟨y, rfl⟩)
      · simp only [hne, ne_eq, not_false_eq_true, ↓reduceDIte]
        exact ⟨(x, y), hEq, rfl⟩
  -- Auxiliary ribBox / core / flatMeridian helpers for `SwarmV5FinalM1Pre`:
  have hrib_not_thick : ∀ (k : S.κ) {z : Euc4}, z ∈ Metric.ball (0 : Euc4) 2 → z ∈ swarmW09CSymRibUnivBox →
      close2CornerEmbedUnit true ((B.setup.itemC (B.eκ k)).ε_c • (swarmW09CSymScale35 • z)) ∉
        Metric.thickening (B.setup.itemR (B.eκ k)).r_e parabLensBdry4D := fun k z hz2 hz =>
    swarmW09C_sym35_symRibUnivBox_not_mem_thickening
      (B.setup.itemC (B.eκ k)).hε_c_pos (B.setup.itemC (B.eκ k)).hε_c_le
      (swarmW09C_itemR_re_lt_div30 B.setup (B.eκ k)) hz2 hz
  -- Build a single dummy `aux0` at `ε = 1/64` to reuse `aux0.ribBox_disj_bodyObs` & `aux0.ribBox_disj_whitney_band`:
  obtain ⟨aux0⟩ := swarmW09C_build_auxSymSpheres QNF T (fun _ => (1 / 64 : ℝ))
    (fun _ => by norm_num) (fun _ => le_rfl)
  refine ⟨fb, ⟨{
    C_par := C_par
    hR_par := hR_par
    C_par_pw := fun k l hkl => (pkg.CC.pairwise_disjoint hkl).mono (hC_sub_corner k) (hC_sub_corner l)
    C_par_sub_corner := hC_sub_corner
    C_par_ball2_sub_corner4 := hC_ball2_sub4
    b_MA_par := fun k => swarmW09CFourBdy QNF (k, 2)
    b_MB_par := fun k => swarmW09CFourBdy QNF (k, 3)
    MA_par := fun k => T.M_tubed (k, 2)
    MB_par := fun k => T.M_tubed (k, 3)
    MA_par_bij := fun k => T.bij (k, 2)
    MB_par_bij := fun k => T.bij (k, 3)
    ηM_sym := fun _ => swarmW09CSymEtaM
    hηM_pos := fun _ => by unfold swarmW09CSymEtaM; norm_num
    hηM_le1 := fun _ => by unfold swarmW09CSymEtaM; norm_num
    hMA_col := fun k p hp => T.outer_eq_316 (k, 2) p hp
    hMB_col := fun k p hp => T.outer_eq_316 (k, 3) p hp
    env_lf := T.env_lf.subset hEnv_sub
    env_small_doubleFine := fun k =>
      (hasControlDiameter_mono_radius hfine2 (T.env_small k)).mono (hEnv_sub k)
    M_par_avoid_obs := fun k => (T.clear_obs (k, 2)).union_left (T.clear_obs (k, 3))
    M_par_avoid_collar := fun k l => (T.collar_clear (k, 2) l).union_left (T.collar_clear (k, 3) l)
    M_par_avoid_orig_body_punc := fun k l =>
      (T.symMer_disj_body_puncture k l false).union_left (T.symMer_disj_body_puncture k l true)
    M_par_avoid_outer_meridian := fun k l b =>
      (T.symMer_disj_outer_rawMer k l false b).union_left (T.symMer_disj_outer_rawMer k l true b)
    M_par_avoid_whitney_band := fun k l => by
      change Disjoint _ ((S.whitney l).framing '' {p : StandardHandle | S3.bandStart l ≤ ‖(p.1 : Euc 2)‖})
      rw [FQ.bandStart_eq l]
      exact (T.symMer_disj_whitney_band k l false).union_left (T.symMer_disj_whitney_band k l true)
    M_par_avoid_foreign_model := fun k l hkl => by
      rw [Set.disjoint_left]; rintro y (hA | hB) ⟨z, hz, rfl⟩
      · have h4 : (C_par l).scaledEmbed z ∈ (pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 :=
          hC_ball2_sub4 l ⟨z, Metric.ball_subset_closedBall (swarmW09C_symCoreUnivBox_subset_ball2 hz), rfl⟩
        rcases T.rng_sub (k, 2) hA with (hraw | himg) | hg
        · obtain ⟨p, hp⟩ := hraw
          have hmem_k : (C_par l).scaledEmbed z ∈ (pkg.CC.chart k).chart.imgBall := by
            rw [← hp]
            exact hC_sub_corner k ((C_par k).scaledEmbed_subset_imgBall (hR_par k).le
              ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
                (swarmW09C_symFlatMerA_mem_ball2 p)), rfl⟩)
          have hmem_l : (C_par l).scaledEmbed z ∈ (pkg.CC.chart l).chart.imgBall :=
            (pkg.CC.chart l).chart.scaledEmbed_subset_imgBall (pkg.CC.chart l).scale_four.le h4
          exact Set.disjoint_left.mp (pkg.CC.pairwise_disjoint hkl) hmem_k hmem_l
        · exact Set.disjoint_left.mp (T.imgBall_symCore_clear (k, 2) l) himg ⟨z, hz, rfl⟩
        · exact Set.disjoint_left.mp (T.g_clear_disj_charts (k, 2) l) hg h4
      · have h4 : (C_par l).scaledEmbed z ∈ (pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 :=
          hC_ball2_sub4 l ⟨z, Metric.ball_subset_closedBall (swarmW09C_symCoreUnivBox_subset_ball2 hz), rfl⟩
        rcases T.rng_sub (k, 3) hB with (hraw | himg) | hg
        · obtain ⟨p, hp⟩ := hraw
          have hmem_k : (C_par l).scaledEmbed z ∈ (pkg.CC.chart k).chart.imgBall := by
            rw [← hp]
            exact hC_sub_corner k ((C_par k).scaledEmbed_subset_imgBall (hR_par k).le
              ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
                (swarmW09C_symFlatMerB_mem_ball2 p)), rfl⟩)
          have hmem_l : (C_par l).scaledEmbed z ∈ (pkg.CC.chart l).chart.imgBall :=
            (pkg.CC.chart l).chart.scaledEmbed_subset_imgBall (pkg.CC.chart l).scale_four.le h4
          exact Set.disjoint_left.mp (pkg.CC.pairwise_disjoint hkl) hmem_k hmem_l
        · exact Set.disjoint_left.mp (T.imgBall_symCore_clear (k, 3) l) himg ⟨z, hz, rfl⟩
        · exact Set.disjoint_left.mp (T.g_clear_disj_charts (k, 3) l) hg h4
    M_par_avoid_corner_W := fun k l side => by
      rw [Set.disjoint_left]; rintro y ⟨hyM, hyW⟩ hyC
      cases side
      · have hnotg : y ∉ Set.range (T.g_clear (k, 2)).framing := fun hg =>
          Set.disjoint_left.mp (T.g_clear_disj_charts (k, 2) l) hg hyC
        exact Set.disjoint_left.mp (T.symMer_raw_pipe_disj_whitney k l false) ⟨hyM, hnotg⟩ hyW
      · have hnotg : y ∉ Set.range (T.g_clear (k, 3)).framing := fun hg =>
          Set.disjoint_left.mp (T.g_clear_disj_charts (k, 3) l) hg hyC
        exact Set.disjoint_left.mp (T.symMer_raw_pipe_disj_whitney k l true) ⟨hyM, hnotg⟩ hyW
    ribBox_avoid_bodyObs := aux0.ribBox_disj_bodyObs
    ribBox_avoid_collar := fun k l => by
      rw [Set.disjoint_left]; rintro _ ⟨z, ⟨hz2, hz⟩, rfl⟩ hcol
      rw [swarmW09CSymChart35_scaledEmbed_eq] at hcol
      exact Set.disjoint_left.mp (QNF.hCol_all_disj_of_not_thick k l {swarmW09CSymScale35 • z}
          (Set.singleton_subset_iff.mpr (swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall hz2)))
          (fun z' hz' => by rw [Set.mem_singleton_iff.mp hz']; exact hrib_not_thick k hz2 hz))
        ⟨_, Set.mem_singleton _, rfl⟩ hcol
    ribBox_avoid_whitney_band := fun k l => by
      change Disjoint _ ((S.whitney l).framing '' {p : StandardHandle | S3.bandStart l ≤ ‖(p.1 : Euc 2)‖})
      rw [FQ.bandStart_eq l]
      exact aux0.ribBox_disj_whitney_band k l
    ribBox_avoid_outer_meridian := fun k l b => by
      rw [Set.disjoint_left]; rintro _ ⟨z, ⟨hz2, hz⟩, rfl⟩ ⟨p, _, hp⟩
      have h4 : swarmW09CSymScale35 • z ∈ Metric.closedBall (0 : Euc4) 4 :=
        swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall hz2)
      by_cases hkl : k = l
      · subst hkl
        rw [swarmW09CSymChart35_scaledEmbed_eq, hraw_model k b p] at hp
        cases b
        · have hz_eq := (pkg.CC.chart k).chart.scaledEmbed_injOn (pkg.CC.chart k).scale_four.le
            (h24 (swarmModelMeridianA_framing_subset_ball2 ⟨p, rfl⟩)) h4 hp
          exact (swarmW09C_sym35_symRibUnivBox_disj_rawMeridians hz).1 ⟨p, hz_eq⟩
        · have hz_eq := (pkg.CC.chart k).chart.scaledEmbed_injOn (pkg.CC.chart k).scale_four.le
            (h24 (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)) h4 hp
          exact (swarmW09C_sym35_symRibUnivBox_disj_rawMeridians hz).2 ⟨p, hz_eq⟩
      · have hk_img : (C_par k).scaledEmbed z ∈ (pkg.CC.chart k).chart.imgBall :=
          (pkg.CC.chart k).chart.scaledEmbed_subset_imgBall (pkg.CC.chart k).scale_four.le
            (hC_ball2_sub4 k ⟨z, Metric.ball_subset_closedBall hz2, rfl⟩)
        have hl_img : pkg.rawMeridianFraming l b p ∈ (pkg.CC.chart l).chart.imgBall :=
          pkg.rawMeridianFraming_subset_imgBall l b ⟨p, rfl⟩
        exact Set.disjoint_left.mp (pkg.CC.pairwise_disjoint hkl) hk_img (hp ▸ hl_img)
    U_cap_avoid_ribBox := fun k l b => by
      cases b
      · exact T.mer_disj_symRib k l false
      · exact T.mer_disj_symRib k l true
    chart_ball2_avoid_orig_body_punc := fun k l => swarmW09C_sym35_ball2_disj_body_puncture B k l
    W_foreign_avoid_chart := fun k l hkl =>
      (QNF.hQNF_foreign k l hkl).symm.mono_right (hC_ball2_sub4 k)
    M_bad := M_bad
    M_bad_fin := hM_bad_fin
    M_bad_sub_half := fun k side u hu => by
      rcases hu with ⟨x, rfl, ⟨y, hyx, hEq⟩ | ⟨l, s', y, hne, hEq⟩⟩
      · exact lt_of_le_of_lt (T.only_in_self (k, if side then 3 else 2) x y hyx.symm hEq).1 (hρ_lt _)
      · have hkt_ne : (k, if side then (3 : Fin 4) else 2) ≠ (l, if s' then 3 else 2) := fun h => hne (by
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          dsimp only at h1 h2; subst h1; cases side <;> cases s' <;> simp at h2 ⊢)
        exact lt_of_le_of_lt (T.only_in_ne _ _ hkt_ne x y hEq).1 (hρ_lt _)
    M_self_dp_in_bad := fun k side a b hab hEq => by
      cases side
      · exact ⟨⟨a, rfl, Or.inl ⟨b, hab.symm, hEq⟩⟩, ⟨b, rfl, Or.inl ⟨a, hab, hEq.symm⟩⟩⟩
      · exact ⟨⟨a, rfl, Or.inl ⟨b, hab.symm, hEq⟩⟩, ⟨b, rfl, Or.inl ⟨a, hab, hEq.symm⟩⟩⟩
    M_cross_in_bad := fun k l s₁ s₂ a b hne hEq => by
      cases s₁ <;> cases s₂ <;> exact ⟨a, rfl, Or.inr ⟨l, _, b, hne, hEq⟩⟩
    M_int_avoid_neck_rib := fun k side ε hε0 hε1 u hu hmem => by
      obtain ⟨z, hz, hzEq⟩ := hmem
      have hz_cl2 : z ∈ Metric.closedBall (0 : Euc4) 2 := by
        rcases hz with (hN | hR) | hR
        · exact Metric.ball_subset_closedBall
            (swarmW09C_symCoreUnivBox_subset_ball2 (swarmV5Final_symNeckSet_subset_coreUniv hε0 hε1 hN))
        · exact swarmW09C_symRibUnivBox_subset_closedBall2 (swarmV5Final_symRibBoxes_subset_univ (Or.inl hR))
        · exact swarmW09C_symRibUnivBox_subset_closedBall2 (swarmV5Final_symRibBoxes_subset_univ (Or.inr hR))
      have hz_cl4 : (C_par k).scaledEmbed z ∈ (pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 :=
        hC_ball2_sub4 k ⟨z, hz_cl2, rfl⟩
      have hraw_contra : ∀ (s : Bool) (p : StandardHandle), ‖(p.1 : Euc 2)‖ ≤ 1 / 2 →
          (if s then (C_par k).scaledEmbed (symFlatMeridianB swarmW09CSymEtaM p)
           else (C_par k).scaledEmbed (symFlatMeridianA swarmW09CSymEtaM p)) ≠
          (C_par k).scaledEmbed z := by
        intro s p hp hEq
        have hz_eq : (if s then symFlatMeridianB swarmW09CSymEtaM p
            else symFlatMeridianA swarmW09CSymEtaM p) = z := by
          apply (C_par k).scaledEmbed_injOn (hR_par k).le
          · cases s
            · exact h24 (swarmW09C_symFlatMerA_mem_ball2 p)
            · exact h24 (swarmW09C_symFlatMerB_mem_ball2 p)
          · exact Metric.closedBall_subset_closedBall (by norm_num) hz_cl2
          · cases s <;> exact hEq
        rcases hz with (⟨q, ⟨hB, hA⟩, rfl⟩ | hRB) | hRA
        · have h0 : symCore ε q.1 = symModel ε 0 (q.1, 0) := by rw [symModel_zero]
          have hp_sq : ‖(p.1 : Euc 2)‖ ^ 2 ≤ 1 / 2 := by nlinarith [norm_nonneg (p.1 : Euc 2)]
          cases s
          · exact swarmW09C_symModel_disj_symFlatMerA_half hε0 hε1 le_rfl (by norm_num) q
              (by simp) (by linarith) p hp_sq (h0.symm.trans hz_eq.symm)
          · exact swarmW09C_symModel_disj_symFlatMerB_half hε0 hε1 le_rfl (by norm_num) q
              (by simp) (by linarith) p hp_sq (h0.symm.trans hz_eq.symm)
        · cases s
          · simp only [Bool.false_eq_true, ↓reduceIte] at hz_eq
            exact swarmV5Final_symFlatMerA_half_not_rib p hp (hz_eq.symm ▸ swarmV5Final_symRibBoxes_subset_univ (Or.inl hRB))
          · simp only [↓reduceIte] at hz_eq
            exact swarmV5Final_symFlatMerB_half_not_rib p hp (hz_eq.symm ▸ swarmV5Final_symRibBoxes_subset_univ (Or.inl hRB))
        · cases s
          · simp only [Bool.false_eq_true, ↓reduceIte] at hz_eq
            exact swarmV5Final_symFlatMerA_half_not_rib p hp (hz_eq.symm ▸ swarmV5Final_symRibBoxes_subset_univ (Or.inr hRA))
          · simp only [↓reduceIte] at hz_eq
            exact swarmV5Final_symFlatMerB_half_not_rib p hp (hz_eq.symm ▸ swarmV5Final_symRibBoxes_subset_univ (Or.inr hRA))
      let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hp0_eq : (if side then (T.M_tubed (k, 3)).framing else (T.M_tubed (k, 2)).framing) p0 =
          (C_par k).scaledEmbed z := by cases side <;> exact hzEq.symm
      by_cases h316 : (3 / 16 : ℝ) ≤ ‖(u : Euc 2)‖
      · cases side
        · simp only [Bool.false_eq_true, ↓reduceIte] at hp0_eq
          rw [T.outer_eq_316 (k, 2) p0 h316] at hp0_eq
          exact hraw_contra false p0 hu hp0_eq
        · simp only [↓reduceIte] at hp0_eq
          rw [T.outer_eq_316 (k, 3) p0 h316] at hp0_eq
          exact hraw_contra true p0 hu hp0_eq
      · have hlt : ‖(p0.1 : Euc 2)‖ < 3 / 16 := lt_of_not_ge h316
        cases side
        · simp only [Bool.false_eq_true, ↓reduceIte] at hp0_eq
          rcases T.in_added (k, 2) p0 hlt with (⟨q, hq, hqEq⟩ | himg) | hg
          · exact hraw_contra false q (le_trans hq (by norm_num)) (hqEq.trans hp0_eq)
          · rw [hp0_eq] at himg
            rcases hz with (hN | hR) | hR
            · exact Set.disjoint_left.mp (T.imgBall_symCore_clear (k, 2) k) himg
                ⟨z, swarmV5Final_symNeckSet_subset_coreUniv hε0 hε1 hN, rfl⟩
            · exact Set.disjoint_left.mp (T.imgBall_symRib_clear (k, 2) k) himg
                ⟨z, swarmV5Final_symRibBoxes_subset_univ (Or.inl hR), rfl⟩
            · exact Set.disjoint_left.mp (T.imgBall_symRib_clear (k, 2) k) himg
                ⟨z, swarmV5Final_symRibBoxes_subset_univ (Or.inr hR), rfl⟩
          · exact Set.disjoint_left.mp (T.g_clear_disj_charts (k, 2) k) (hp0_eq ▸ hg) hz_cl4
        · simp only [↓reduceIte] at hp0_eq
          rcases T.in_added (k, 3) p0 hlt with (⟨q, hq, hqEq⟩ | himg) | hg
          · exact hraw_contra true q (le_trans hq (by norm_num)) (hqEq.trans hp0_eq)
          · rw [hp0_eq] at himg
            rcases hz with (hN | hR) | hR
            · exact Set.disjoint_left.mp (T.imgBall_symCore_clear (k, 3) k) himg
                ⟨z, swarmV5Final_symNeckSet_subset_coreUniv hε0 hε1 hN, rfl⟩
            · exact Set.disjoint_left.mp (T.imgBall_symRib_clear (k, 3) k) himg
                ⟨z, swarmV5Final_symRibBoxes_subset_univ (Or.inl hR), rfl⟩
            · exact Set.disjoint_left.mp (T.imgBall_symRib_clear (k, 3) k) himg
                ⟨z, swarmV5Final_symRibBoxes_subset_univ (Or.inr hR), rfl⟩
          · exact Set.disjoint_left.mp (T.g_clear_disj_charts (k, 3) k) (hp0_eq ▸ hg) hz_cl4
    x_sym := x_sym
    x_sym_pos := hx_pos
    x_sym_lt_band := fun k => by rw [FQ.bandStart_eq k]; exact hx_lt k
    x_sym_hit := hx_hit
    x_sym_ne_q := hx_neq
    x_sym_transverse := hx_tr
    x_sym_unique_model := fun k l ε hε0 hε1 x q _ _ hEq => by
      rw [swarmW09CSymChart35_scaledEmbed_eq] at hEq
      have hz4 : swarmW09CSymScale35 • symCore ε q.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
        swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall
          (symCore_mem_ball2 hε0 (hε1.trans (by norm_num)) q))
      by_cases hkl : k = l
      · subst hkl
        have hQ := QNF.hQNF_own_sub k x _ hz4 hEq
        have hQ0 : symCore ε q.1 ∈ DiffTop.ModelWhitneyQuarter := by
          rcases hQ with ⟨h0, h1, h2, h3⟩
          simp only [PiLp.smul_apply, smul_eq_mul, swarmW09CSymScale35] at h0 h1 h2 h3
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        have hqp : q = symHitPole := (symCore_mem_whitneyQuarter_iff hε0 q).mp hQ0
        subst hqp
        rw [symCore_at_hitPole, ← swarmW09CSymChart35_scaledEmbed_eq] at hEq
        exact ⟨rfl, hx_uniq k x hEq, rfl⟩
      · exact False.elim (Set.disjoint_left.mp (QNF.hQNF_foreign k l hkl) ⟨_, hz4, rfl⟩ ⟨x, hEq⟩)
    x_sym_not_dp := fun k l y hne hEq => by
      rw [hx_hit k] at hEq
      by_cases hlk : l = k
      · subst hlk; exact hne (Prod.ext rfl (hx_uniq l y hEq))
      · have hmem2 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.closedBall (0 : Euc4) 2 := by
          rw [mem_closedBall_zero_iff]
          have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
            simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
          nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
        exact Set.disjoint_left.mp (QNF.hQNF_foreign k l (Ne.symm hlk))
          (hC_ball2_sub4 k ⟨_, hmem2, rfl⟩) ⟨y, hEq⟩
    W_avoid_chart_rib_and_Mcollar := fun k l x => by
      constructor
      · rintro ⟨z, hz, hzEq⟩
        have hzU := swarmV5Final_symRibBoxes_subset_univ hz
        have hz4 := swarmW09C_sym35_mem_closedBall4 (swarmW09C_symRibUnivBox_subset_closedBall2 hzU)
        by_cases hkl : k = l
        · subst hkl
          rw [swarmW09CSymChart35_scaledEmbed_eq] at hzEq
          have hQ := QNF.hQNF_own_sub k x _ hz4 hzEq.symm
          have h0 : 0 ≤ z 0 := by have := hQ.1; change 0 ≤ (3 / 5 : ℝ) * z 0 at this; linarith
          rcases hzU.2 with ⟨h0', _⟩ | ⟨_, h0'⟩ <;> linarith
        · exact Set.disjoint_left.mp (QNF.hQNF_foreign k l hkl)
            (hC_ball2_sub4 k ⟨z, swarmW09C_symRibUnivBox_subset_closedBall2 hzU, rfl⟩) ⟨x, hzEq.symm⟩
      · intro side u hu hEq
        let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        have h316 : (3 / 16 : ℝ) ≤ ‖(p0.1 : Euc 2)‖ := by change (3 / 16 : ℝ) ≤ ‖(u : Euc 2)‖; linarith
        cases side
        · have hmemM : (S.whitney l).core x ∈ Set.range (T.M_tubed (k, 2)).framing := ⟨p0, hEq.symm⟩
          have hmemC : (S.whitney l).core x ∈ (pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
            rw [hEq]
            change (T.M_tubed (k, 2)).framing p0 ∈ _
            rw [T.outer_eq_316 (k, 2) p0 h316]
            exact hC_ball2_sub4 k ⟨_, Metric.ball_subset_closedBall (swarmW09C_symFlatMerA_mem_ball2 p0), rfl⟩
          have hnotg : (S.whitney l).core x ∉ Set.range (T.g_clear (k, 2)).framing := fun hg =>
            Set.disjoint_left.mp (T.g_clear_disj_charts (k, 2) k) hg hmemC
          exact Set.disjoint_left.mp (T.symMer_raw_pipe_disj_whitney k l false) ⟨hmemM, hnotg⟩ ⟨x, rfl⟩
        · have hmemM : (S.whitney l).core x ∈ Set.range (T.M_tubed (k, 3)).framing := ⟨p0, hEq.symm⟩
          have hmemC : (S.whitney l).core x ∈ (pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
            rw [hEq]
            change (T.M_tubed (k, 3)).framing p0 ∈ _
            rw [T.outer_eq_316 (k, 3) p0 h316]
            exact hC_ball2_sub4 k ⟨_, Metric.ball_subset_closedBall (swarmW09C_symFlatMerB_mem_ball2 p0), rfl⟩
          have hnotg : (S.whitney l).core x ∉ Set.range (T.g_clear (k, 3)).framing := fun hg =>
            Set.disjoint_left.mp (T.g_clear_disj_charts (k, 3) k) hg hmemC
          exact Set.disjoint_left.mp (T.symMer_raw_pipe_disj_whitney k l true) ⟨hmemM, hnotg⟩ ⟨x, rfl⟩
    U_transverse_M_par := fun k l b s x u => by
      cases b <;> cases s
      · exact T.four_transverse (k, 0) (l, 2) x u (by intro h; have := congrArg (fun z => z.1.2) h; norm_num at this)
      · exact T.four_transverse (k, 0) (l, 3) x u (by intro h; have := congrArg (fun z => z.1.2) h; norm_num at this)
      · exact T.four_transverse (k, 1) (l, 2) x u (by intro h; have := congrArg (fun z => z.1.2) h; norm_num at this)
      · exact T.four_transverse (k, 1) (l, 3) x u (by intro h; have := congrArg (fun z => z.1.2) h; norm_num at this)
    M_par_transverse := fun l₁ l₂ s₁ s₂ u₁ u₂ hne => by
      cases s₁ <;> cases s₂
      · exact T.four_transverse (l₁, 2) (l₂, 2) u₁ u₂ (fun h => hne (by
          have h1 := congrArg (fun z => z.1.1) h; have h2 := congrArg Prod.snd h
          dsimp only at h1 h2; subst h1; subst h2; rfl))
      · exact T.four_transverse (l₁, 2) (l₂, 3) u₁ u₂ (by intro h; have := congrArg (fun z => z.1.2) h; norm_num at this)
      · exact T.four_transverse (l₁, 3) (l₂, 2) u₁ u₂ (by intro h; have := congrArg (fun z => z.1.2) h; norm_num at this)
      · exact T.four_transverse (l₁, 3) (l₂, 3) u₁ u₂ (fun h => hne (by
          have h1 := congrArg (fun z => z.1.1) h; have h2 := congrArg Prod.snd h
          dsimp only at h1 h2; subst h1; subst h2; rfl))
    U_M_par_hit_interior := fun k l b s x u hHit => by
      cases b <;> cases s
      · have h := T.only_in_ne (k, 0) (l, 2) (by intro he; have := congrArg Prod.snd he; norm_num at this) x u hHit
        exact ⟨lt_of_le_of_lt h.1 (hρ_lt _), hρ_sq _ u h.2⟩
      · have h := T.only_in_ne (k, 0) (l, 3) (by intro he; have := congrArg Prod.snd he; norm_num at this) x u hHit
        exact ⟨lt_of_le_of_lt h.1 (hρ_lt _), hρ_sq _ u h.2⟩
      · have h := T.only_in_ne (k, 1) (l, 2) (by intro he; have := congrArg Prod.snd he; norm_num at this) x u hHit
        exact ⟨lt_of_le_of_lt h.1 (hρ_lt _), hρ_sq _ u h.2⟩
      · have h := T.only_in_ne (k, 1) (l, 3) (by intro he; have := congrArg Prod.snd he; norm_num at this) x u hHit
        exact ⟨lt_of_le_of_lt h.1 (hρ_lt _), hρ_sq _ u h.2⟩
    M_par_hit_interior := fun l₁ l₂ s₁ s₂ u₁ u₂ hne hHit => by
      cases s₁ <;> cases s₂
      · by_cases hl : l₁ = l₂
        · subst hl
          have h := T.only_in_self (l₁, 2) u₁ u₂ (fun h => hne (by subst h; rfl)) hHit
          exact ⟨hρ_sq _ u₁ h.1, hρ_sq _ u₂ h.2⟩
        · have h := T.only_in_ne (l₁, 2) (l₂, 2) (fun he => hl (congrArg Prod.fst he)) u₁ u₂ hHit
          exact ⟨hρ_sq _ u₁ h.1, hρ_sq _ u₂ h.2⟩
      · have h := T.only_in_ne (l₁, 2) (l₂, 3) (by intro he; have := congrArg Prod.snd he; norm_num at this) u₁ u₂ hHit
        exact ⟨hρ_sq _ u₁ h.1, hρ_sq _ u₂ h.2⟩
      · have h := T.only_in_ne (l₁, 3) (l₂, 2) (by intro he; have := congrArg Prod.snd he; norm_num at this) u₁ u₂ hHit
        exact ⟨hρ_sq _ u₁ h.1, hρ_sq _ u₂ h.2⟩
      · by_cases hl : l₁ = l₂
        · subst hl
          have h := T.only_in_self (l₁, 3) u₁ u₂ (fun h => hne (by subst h; rfl)) hHit
          exact ⟨hρ_sq _ u₁ h.1, hρ_sq _ u₂ h.2⟩
        · have h := T.only_in_ne (l₁, 3) (l₂, 3) (fun he => hl (congrArg Prod.fst he)) u₁ u₂ hHit
          exact ⟨hρ_sq _ u₁ h.1, hρ_sq _ u₂ h.2⟩
    U_M_par_pair_fill := fun k l b s => by
      cases b <;> cases s
      · exact T.distinct_pair_fill (k, 0) (l, 2) (by intro he; have := congrArg Prod.snd he; norm_num at this)
      · exact T.distinct_pair_fill (k, 0) (l, 3) (by intro he; have := congrArg Prod.snd he; norm_num at this)
      · exact T.distinct_pair_fill (k, 1) (l, 2) (by intro he; have := congrArg Prod.snd he; norm_num at this)
      · exact T.distinct_pair_fill (k, 1) (l, 3) (by intro he; have := congrArg Prod.snd he; norm_num at this)
    M_par_distinct_pair_fill := fun l₁ l₂ s₁ s₂ hne => by
      cases s₁ <;> cases s₂
      · exact T.distinct_pair_fill (l₁, 2) (l₂, 2) (fun he => hne (Prod.ext (Prod.mk.inj he).1 rfl))
      · exact T.distinct_pair_fill (l₁, 2) (l₂, 3) (by intro he; have := congrArg Prod.snd he; norm_num at this)
      · exact T.distinct_pair_fill (l₁, 3) (l₂, 2) (by intro he; have := congrArg Prod.snd he; norm_num at this)
      · exact T.distinct_pair_fill (l₁, 3) (l₂, 3) (fun he => hne (Prod.ext (Prod.mk.inj he).1 rfl))
    M_par_self_pair_fill := fun l s => by
      cases s
      · exact T.self_pair_fill (l, 2)
      · exact T.self_pair_fill (l, 3)
    build_sym := fun ε hε0 hε1 => by
      obtain ⟨aux⟩ := swarmW09C_build_auxSymSpheres QNF T ε hε0 hε1
      have hxsym_eq : ∀ k, aux.x_sym k = x_sym k := fun k => by
        have hhit := aux.x_sym_hit k
        have hcore : (aux.sph k).sphere.core symHitPole =
            (C_par k).scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) := by
          change (aux.sph k).sphere.framing (symHitPole, ⟨0, mem_closedBall_self zero_le_one⟩) = _
          have hB : 1 / 128 < symRadSqB symHitPole.1 := by
            unfold symRadSqB symHitPole symAxisB
            have h0 : symB2 (0 : ℝ) = 0 := symB2_eq_zero (by norm_num)
            simp [h0]; norm_num
          have hA : 1 / 128 < symRadSqA symHitPole.1 := by
            unfold symRadSqA symHitPole symAxisA
            have h0 : symB2 (0 : ℝ) = 0 := symB2_eq_zero (by norm_num)
            simp [h0]; norm_num
          rw [(aux.sph k).model_agree symHitPole ⟨0, mem_closedBall_self zero_le_one⟩ hB hA,
            symModel_zero, symCore_at_hitPole]
        exact hx_uniq k (aux.x_sym k) (hhit.trans hcore)
      exact ⟨{
        sph := aux.sph
        framing_sub_env := fun k y hy => by
          rcases (aux.sph k).framing_subset hy with (hA | hB) | hBall
          · exact Or.inl (Or.inl hA)
          · exact Or.inl (Or.inr hB)
          · exact Or.inr (Set.image_mono Metric.ball_subset_closedBall hBall)
        framing_disj_bodyObs := aux.framing_disj_bodyObs
        framing_disj_outerCollar := aux.framing_disj_outerCollar
        framing_disj_whitney_band := fun k l => by
          change Disjoint _ ((S.whitney l).framing '' {p : StandardHandle | S3.bandStart l ≤ ‖(p.1 : Euc 2)‖})
          rw [FQ.bandStart_eq l]
          exact aux.framing_disj_whitney_band k l
        framing_disj_outer_rawMer := aux.framing_disj_outer_rawMer
        model_disj_U := fun k l b q w hB hA => by
          cases b
          · exact aux.model_disj_mer k l false q w hB hA
          · exact aux.model_disj_mer k l true q w hB hA
        model_disj_other_sym := aux.model_disj_other_sym
        model_disj_own_caps := aux.model_disj_own_caps
        model_whitney_hits := fun k l q x hB hA hEq => by
          obtain ⟨rfl, rfl, hx⟩ := aux.model_whitney_hits k l q x hB hA hEq
          exact ⟨rfl, rfl, hx.trans (hxsym_eq k)⟩
      }⟩
  }⟩⟩

/-- **Flagship Theorem #3 (Module 2)**: Final Frontier #2 M4 Master Closure with **BASE AND M1
ALREADY DISCHARGED UNCONDITIONALLY**! Only strictly-linear `SwarmV5FinalM2Hyp` and
`SwarmV5FinalM3Hyp` remain to prove literal `P1AWhitneyCompletionHyp_v5_canon`! -/
theorem swarmV5Final_m4_p1aWhitneyCompletionHyp_v5_canon_of_M2_M3
    (hM2 : SwarmV5FinalM2Hyp)
    (hM3 : SwarmV5FinalM3Hyp) :
    P1AWhitneyCompletionHyp_v5_canon := by
  apply swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨fb, ⟨pre⟩⟩ := swarmV5Final_exists_base_and_m1 η_fill P A
  obtain ⟨m2⟩ := hM2 η_fill P A fb pre
  obtain ⟨caps⟩ := hM3 η_fill P A fb pre m2
  exact ⟨m2.S3', fb.B.hcoreF, fun i => by change (fb.B.S3.S.G' i).core = _; rw [fb.B.hG_eq], ⟨caps⟩⟩

end UnifiedBaseAndM1Closure

#print axioms swarmV5Final_exists_base_and_m1
#print axioms swarmV5Final_m4_p1aWhitneyCompletionHyp_v5_canon_of_M2_M3

end Poincare4DModern.Core
