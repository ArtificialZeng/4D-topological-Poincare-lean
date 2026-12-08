import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_02B_BaseM1WithOwnBody4D

/-! Fixed-tubing base of the own-body M1 construction from Extra 02B. The two unshifted meridians remain definitionally the prescribed first-piping discs. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {η_fill : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
  (FQ : SwarmV5FineStage3QNF η_fill P A) (T : SwarmW09CUnifiedFourTubing FQ.Q)

include FQ T in
def cdxAstra25_tubingBase : SwarmV5FinalBase η_fill P A := by
  classical
  let QNF := FQ.Q
  let B := QNF.B
  let S3 := B.S3
  let S := S3.S
  let pkg := S3.pkg
  let δ := stage4PieceRadius_A3 η_fill
  have hfine1 : ∀ t, p1aFineStage3Radius δ t ≤ chainControlRadius δ 3 (by omega) t :=
    swarmV5Seal_p1aFineStage3_le_chain3 δ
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
  exact fb

#print axioms cdxAstra25_tubingBase
end Poincare4DModern.Core
