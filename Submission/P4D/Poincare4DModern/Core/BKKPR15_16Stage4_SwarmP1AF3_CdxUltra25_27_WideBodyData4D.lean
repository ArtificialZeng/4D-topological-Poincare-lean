import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_27_WideBodyInterface4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_22_WideCaseAGlueAdapter4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_11_TwoWallOpenBase4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_12_ParallelSeamClosedClear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2C2_GlobalBodyFamily4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
Global body family on the actual wide Case-A glued-neck interface. The
original compact kept-base and puncture assembly argument is retained,
with both full attaching walls cleared on the open base. The new wide
torus maps clear the complete B wall and the fixed collar/Stage-1/dual/core
obstacles. The closed base retains its seam-compatible thin-B condition.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private s2b_framedDiskBoundary_of_glued from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2C2_GlobalBodyFamily4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}



set_option maxHeartbeats 6000000 in
theorem cdxUltra25_exists_wideBodyData
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise (Disjoint on fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall))
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
    {ρ_B : Qv.Q.S.κ → ℝ} (hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B))
    (hρB_disj : ∀ k j, S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B))
    (W : CdxUltra25WideGlobalPlan Sel V ρ_B)
    (GN : CdxUltra25WideGluedNeckAndOuterData W)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) :
    Nonempty (CdxUltra25WideBodyData GN) := by
  let Plan := W.old
  have hThinB_sub : s2bThinCapBdyB Qv ρ_B ⊆ v6StepDKbB Qv := by
    intro z hz
    obtain ⟨m,hm⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨m,Set.image_subset_range _ _ hm⟩
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  -- Helper: `Set.range (s2bParBdry x).map` lies inside `(S1.t x.1).torusMap t_x.2.1 '' modelPuncturedTorus4D`.
  have hBdy_tor (x : Idx) :
      Set.range (s2bParBdry x).map ⊆
        (S1.t x.1).torusMap (s2bParBranchTorusIdx x).2.1 '' modelPuncturedTorus4D := by
    rintro _ ⟨q, rfl⟩
    rcases x with ⟨kx, ⟨jx | jx, hx⟩⟩
    · exact ⟨torusBasisAMap q, s2bCollarOutPt_mem_model false q, rfl⟩
    · exact ⟨torusBasisBMap q, s2bCollarOutPt_mem_model true q, rfl⟩
  have hBdy_T (x : Idx) : Set.range (s2bParBdry x).map ⊆ (S1.T x.1).stage.toThickened.thickening := fun y hy =>
    S1.stage1_thickening_eq x.1 ▸ Or.inr (mem_iUnion.mpr ⟨(s2bParBranchTorusIdx x).2.1, hBdy_tor x hy⟩)
  -- Helper: `Set.range (s2bParBdry x).map` is disjoint from `S1.B.swarmRetainedBase S1.ρ x.1` and other tori on `x.1`.
  have hBdy_disj_ret (x : Idx) : Disjoint (Set.range (s2bParBdry x).map) (S1.B.swarmRetainedBase S1.ρ x.1) := by
    rcases x with ⟨kx, ⟨jx | jx, hx⟩⟩
    · refine (s2b_stage1ParTorus_away_clear_retBase S1 kx (jx.cast (sep.hG_eq kx)) true).mono_left ?_
      rintro _ ⟨q, rfl⟩
      refine ⟨torusBasisAMap q, ⟨s2bCollarOutPt_mem_model false q, (1 / 8 : ℝ) * (q.1.2 : Euc 2) 0, ?_, ?_⟩, rfl⟩
      · have h1 : |(q.1.2 : Euc 2) 0| ≤ 1 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith only [h1]
      · simp only [↓reduceIte, torusBasisAMap]
        set v := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusBaseE0
        have hv : ‖v‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
        exact (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp q.2)
          (by rw [norm_rotAngle2D, norm_torusAntiE0]) hv.le).2.1
    · refine (s2b_stage1ParTorus_away_clear_retBase S1 kx (jx.cast (sep.hG_eq kx)) false).mono_left ?_
      rintro _ ⟨q, rfl⟩
      refine ⟨torusBasisBMap q, ⟨s2bCollarOutPt_mem_model true q, (1 / 8 : ℝ) * (q.1.2 : Euc 2) 0, ?_, ?_⟩, rfl⟩
      · have h1 : |(q.1.2 : Euc 2) 0| ≤ 1 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith only [h1]
      · simp only [Bool.false_eq_true, ↓reduceIte, torusBasisBMap]
        set v := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0
        have hv : ‖v‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
        exact (torusThickInv_leftInverse (by rw [norm_rotAngle2D, norm_torusAntiE0])
          (mem_sphere_zero_iff_norm.mp q.2) hv.le).1
  -- Step 1: Kept cores `K_base x` and Voronoi open neighborhoods `U_base x ⊇ KeepCoreBdy x`.
  let K_base (x : Idx) : Set ClosedD2 :=
    {u : ClosedD2 | ∀ p : Sel.P x, (GN.glued ⟨x, p⟩).r ≤ ‖(u : Euc 2) - (p.1 : Euc 2)‖}
  have hKbase_cl (x : Idx) : IsClosed (K_base x) := by
    have hEq : K_base x = ⋂ p : Sel.P x, {u : ClosedD2 | (GN.glued ⟨x, p⟩).r ≤ ‖(u : Euc 2) - (p.1 : Euc 2)‖} := by
      ext u; simp [K_base]
    rw [hEq]
    exact isClosed_iInter fun p =>
      isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
  have hKbase_notP (x : Idx) {u : ClosedD2} (hu : u ∈ K_base x) : u ∉ Sel.P x := fun hmem => by
    have hle := hu ⟨u, hmem⟩; rw [sub_self, norm_zero] at hle; linarith only [hle, (GN.glued ⟨x, ⟨u, hmem⟩⟩).hr_pos]
  let KeepCoreBdy (x : Idx) : Set M := (G.C x).disc.core '' K_base x ∪ Set.range (s2bParBdry x).map
  have hKeep_cpt (x : Idx) : IsCompact (KeepCoreBdy x) :=
    ((hKbase_cl x).isCompact.image (G.C x).disc.core.continuous).union
      (isCompact_range (s2bParBdry x).isEmbedding.continuous)
  have hKeep_ne (x : Idx) : (KeepCoreBdy x).Nonempty := ⟨(s2bParBdry x).map extra05E_baseAttPt, Or.inr ⟨_, rfl⟩⟩
  have hKeep_lf : LocallyFinite KeepCoreBdy :=
    G.lf.subset fun x => union_subset ((Set.image_subset_range _ _).trans (G.C x).disc.range_core_subset)
      (by rintro _ ⟨q, rfl⟩; exact ⟨q.1, (G.C x).disc.agrees_boundary q⟩)
  have hKeep_pw : Pairwise (Disjoint on KeepCoreBdy) := fun x₁ x₂ hne => by
    dsimp only [Function.onFun]
    have hB_pw := s2b_parBdry_pw S1 (hG_eq := sep.hG_eq) hne
    rw [Set.disjoint_left]
    rintro pt (⟨u₁, hu₁, rfl⟩ | hB₁) (⟨u₂, hu₂, hEq⟩ | hB₂)
    · exact Sel.pair_disj_off_P x₁ x₂ hne u₁ u₂ (hKbase_notP x₁ hu₁) (hKbase_notP x₂ hu₂) hEq.symm
    · by_cases h1 : (u₁ : Euc 2) ∈ OpenD2
      · exact G.open_disj x₁ u₁ h1 (Or.inl (Or.inl (mem_iUnion.mpr ⟨x₂.1, hBdy_T x₂ hB₂⟩)))
      · have hn1 : ‖(u₁ : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u₁.2)
          (le_of_not_gt fun h => h1 (mem_ball_zero_iff.mpr h))
        let q : attachingRegion := ⟨(u₁, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hn1⟩
        exact Set.disjoint_left.mp hB_pw ⟨q, ((G.C x₁).disc.agrees_boundary q).symm⟩ hB₂
    · by_cases h2 : (u₂ : Euc 2) ∈ OpenD2
      · rw [← hEq] at hB₁
        exact G.open_disj x₂ u₂ h2 (Or.inl (Or.inl (mem_iUnion.mpr ⟨x₁.1, hBdy_T x₁ hB₁⟩)))
      · have hn2 : ‖(u₂ : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u₂.2)
          (le_of_not_gt fun h => h2 (mem_ball_zero_iff.mpr h))
        let q : attachingRegion := ⟨(u₂, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hn2⟩
        exact Set.disjoint_left.mp hB_pw hB₁ ⟨q, ((G.C x₂).disc.agrees_boundary q).symm.trans hEq⟩
    · exact Set.disjoint_left.mp hB_pw hB₁ hB₂
  obtain ⟨U_vor, hUvor_open, hUvor_sub, hUvor_pw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_locallyFinite_closed_Boost KeepCoreBdy hKeep_lf
      (fun x => (hKeep_cpt x).isClosed) hKeep_ne hKeep_pw
  let U_base (x : Idx) := U_vor x ∩ (SwarmV5Close.v5cStage1ExtObstacle S1 x.1)ᶜ
  have hKeep_ext (x : Idx) : Disjoint (KeepCoreBdy x) (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) :=
    Disjoint.union_left
      ((G.core_disj x).mono ((Set.image_subset_range _ _)) subset_union_left)
      (cdxUltra25_parallel_seam_disj_stage1Ext hClear.2.2.1 x)
  have hUbase_open (x : Idx) : IsOpen (U_base x) :=
    (hUvor_open x).inter (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 x.1).isOpen_compl
  have hUbase_sub (x : Idx) : KeepCoreBdy x ⊆ U_base x := fun _ h =>
    ⟨hUvor_sub x h,Set.disjoint_left.mp (hKeep_ext x) h⟩
  have hUbase_pw : Pairwise (Disjoint on U_base) := fun _ _ hne =>
    (hUvor_pw hne).mono inter_subset_left inter_subset_left
  -- Step 2: Closed base obstacle `Z_base x` avoided by `KeepCoreBdy x` (so `s2b_exists_thinNormal_disj_closed` applies!).
  have hAllOuter_cl : IsClosed (⋃ p : S2BPuncIdx Sel, GN.outerShell p) :=
    GN.hOuter_lf.isClosed_iUnion fun p => (GN.hOuter_cpt p).isClosed
  let Z_base (x : Idx) : Set M :=
    (U_base x)ᶜ ∪
    (⋃ p : S2BPuncIdx Sel, GN.outerShell p) ∪
    (⋃ p : {p : S2BPuncIdx Sel // p.1 ≠ x}, (GN.glued p.1).K_neck) ∪
    (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∪
    s2bLocalFillGropeUnion S1 ∪
    extra05E_crescentUnion Qv ∪
    s2bThinCapBdyB Qv ρ_B ∪
    ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf ∪
      ⋃ l : {l : Qv.Q.S.κ // l ≠ x.1}, Set.range (Qv.Q.S.outerCollar l.1).collarMap) ∪
    (⋃ l : {l : Qv.Q.S.κ // l ≠ x.1}, (S1.T l.1).stage.toThickened.thickening) ∪
    S1.B.swarmRetainedBase S1.ρ x.1 ∪
    (⋃ j' : {j' : Fin (S1.C x.1).g // j' ≠ (s2bParBranchTorusIdx x).2.1},
      (S1.t x.1).torusMap j'.1 '' modelPuncturedTorus4D)
  have hZbase_cl (x : Idx) : IsClosed (Z_base x) := by
    have h1 : IsClosed (U_base x)ᶜ := (hUbase_open x).isClosed_compl
    have h3 : IsClosed (⋃ p : {p : S2BPuncIdx Sel // p.1 ≠ x}, (GN.glued p.1).K_neck) :=
      (GN.hKneck_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun p => (GN.glued p.1).hK_compact.isClosed
    have h8 : IsClosed ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf ∪
        ⋃ l : {l : Qv.Q.S.κ // l ≠ x.1}, Set.range (Qv.Q.S.outerCollar l.1).collarMap) :=
      (isCompact_outerCollarClosedHalf.image (Qv.Q.S.outerCollar x.1).isEmbedding.continuous).isClosed.union
        ((Qv.Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun l =>
          (isCompact_range (Qv.Q.S.outerCollar l.1).isEmbedding.continuous).isClosed)
    have h9 : IsClosed (⋃ l : {l : Qv.Q.S.κ // l ≠ x.1}, (S1.T l.1).stage.toThickened.thickening) :=
      ((s2b_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion fun l =>
        (S1.T l.1).stage.toThickened.isCompact_thickening.isClosed
    have h11 : IsClosed (⋃ j' : {j' : Fin (S1.C x.1).g // j' ≠ (s2bParBranchTorusIdx x).2.1},
        (S1.t x.1).torusMap j'.1 '' modelPuncturedTorus4D) :=
      isClosed_iUnion_of_finite fun j' =>
        (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          (((S1.t x.1).htor_cd j'.1).continuousOn.mono ((S1.t x.1).htor_dom j'.1))).isClosed
    exact (((((((((h1.union hAllOuter_cl).union h3).union (s2b_isClosed_iUnion_MA1_exactDualCore sep)).union
      (s2bLocalFillGropeUnion_isClosed S1)).union (extra05E_crescentUnion_isClosed Qv hLift hFull)).union
      hρB_cl).union h8).union h9).union (s2b_isCompact_swarmRetainedBase S1 x.1).isClosed).union h11
  have hKeep_disj_Zbase (x : Idx) : Disjoint (KeepCoreBdy x) (Z_base x) := by
    have hZbase_bdy : Disjoint (Set.range (s2bParBdry x).map) (Z_base x) := by
      rw [Set.disjoint_left]; rintro pt hB hz
      rcases hz with ((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | (h8a | h8b)) | h9) | h10) | h11)
      · exact h1 (hUbase_sub x (Or.inr hB))
      · rcases mem_iUnion.mp h2 with ⟨p, hp⟩; exact Set.disjoint_left.mp (GN.hOuter_disj_bdy p x) hp hB
      · rcases mem_iUnion.mp h3 with ⟨p, hp⟩
        exact Set.disjoint_left.mp (GN.hKneck_disj_zopen p.1) hp (Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1, hBdy_T x hB⟩)))
      · rcases mem_iUnion.mp h4 with ⟨m, hm⟩
        exact Set.disjoint_left.mp (sep.hM1_clear_stage1Tor m x.1 (s2bParBranchTorusIdx x).2.1) (hBdy_tor x hB) hm
      · exact Set.disjoint_left.mp (s2b_stage1ParTorus_clear_localFillGrope S1 (s2bParBranchTorusIdx x).2.2) (hBdy_tor x hB) h5
      · exact Set.disjoint_left.mp (s2b_stage1ParTorus_clear_crescent Qv hLift hCorner_pw hCr_sub hClear (s2bParBranchTorusIdx x).2.2)
          (hBdy_tor x hB) h6
      · exact Set.disjoint_left.mp (hρB_disj x.1 (s2bParBranchTorusIdx x).2.1 (s2bParBranchTorusIdx x).2.2) (hBdy_tor x hB) h7
      · exact Set.disjoint_left.mp (S1.torus_own_collar x.1 (s2bParBranchTorusIdx x).2.1) (hBdy_tor x hB) h8a
      · rcases mem_iUnion.mp h8b with ⟨⟨l, hne⟩, hl⟩
        exact Set.disjoint_left.mp (S1.torus_foreign_collar x.1 l hne.symm (s2bParBranchTorusIdx x).2.1) (hBdy_tor x hB) hl
      · rcases mem_iUnion.mp h9 with ⟨⟨l, hne⟩, hl⟩
        exact Set.disjoint_left.mp (S1.stage1_pw hne.symm) (hBdy_T x hB) hl
      · exact Set.disjoint_left.mp (hBdy_disj_ret x) hB h10
      · rcases mem_iUnion.mp h11 with ⟨⟨j', hne⟩, hj'⟩
        exact Set.disjoint_left.mp ((S1.t x.1).htor_pw hne.symm) (hBdy_tor x hB) hj'
    rw [Set.disjoint_left]; rintro pt (⟨u, hu, rfl⟩ | hB) hz
    · rcases hz with ((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | (h8a | h8b)) | h9) | h10) | h11)
      · exact h1 (hUbase_sub x (Or.inl ⟨u, hu, rfl⟩))
      · rcases mem_iUnion.mp h2 with ⟨p, hp⟩; exact Set.disjoint_left.mp (GN.hOuter_disj_core p x) hp ⟨u, rfl⟩
      · rcases mem_iUnion.mp h3 with ⟨⟨p, hne⟩, hp⟩
        exact Set.disjoint_left.mp (GN.hKneck_disj_core_other p x hne.symm) hp ⟨u, rfl⟩
      · exact Set.disjoint_left.mp (G.core_disj x) ⟨u, rfl⟩ (Or.inr h4)
      · refine Set.disjoint_left.mp (G.core_disj x) ⟨u, rfl⟩ (Or.inl (Or.inl (Or.inr ?_)))
        rcases mem_iUnion.mp h5 with ⟨⟨k₂, j₂⟩, hy₂⟩
        refine mem_iUnion.mpr ⟨k₂, mem_iUnion.mpr ⟨j₂, ?_⟩⟩
        cases hk2 : S1.kind k₂ j₂ with
        | parallelTorus => simp [hk2] at hy₂
        | localFill _ fill _ _ _ _ _ _ =>
          simp only [hk2] at hy₂ ⊢
          obtain ⟨_, ⟨q, ⟨hq1, _⟩, rfl⟩, hqEq⟩ := (union_subset fill.hGA_sub fill.hGB_sub) hy₂
          exact ⟨handleToEuc4 q, ⟨q, hq1.le, rfl⟩, hqEq⟩
      · by_cases hopen : (u : Euc 2) ∈ OpenD2
        · exact G.open_disj x u hopen (Or.inr h6)
        · have hn1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2)
            (le_of_not_gt fun h => hopen (mem_ball_zero_iff.mpr h))
          let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hn1⟩
          exact Set.disjoint_left.mp hZbase_bdy ⟨q, ((G.C x).disc.agrees_boundary q).symm⟩
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h6))))))
      · by_cases hopen : (u : Euc 2) ∈ OpenD2
        · refine G.open_disj x u hopen (Or.inl (Or.inr (Or.inl (Or.inr ?_))))
          rcases mem_iUnion.mp h7 with ⟨m, q, _, hqEq⟩
          exact mem_iUnion.mpr ⟨m, Or.inr ⟨q, hqEq⟩⟩
        · have hn1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2)
            (le_of_not_gt fun h => hopen (mem_ball_zero_iff.mpr h))
          let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hn1⟩
          exact Set.disjoint_left.mp hZbase_bdy ⟨q, ((G.C x).disc.agrees_boundary q).symm⟩
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h7)))))
      · exact Set.disjoint_left.mp (G.core_disj x) ⟨u, rfl⟩ (Or.inl (Or.inr (Or.inl h8a)))
      · exact Set.disjoint_left.mp (G.core_disj x) ⟨u, rfl⟩ (Or.inl (Or.inr (Or.inr h8b)))
      · exact Set.disjoint_left.mp (G.core_disj x) ⟨u, rfl⟩ (Or.inl (Or.inl (Or.inl h9)))
      · by_cases hopen : (u : Euc 2) ∈ OpenD2
        · exact G.open_disj x u hopen (Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1, S1.stage1_thickening_eq x.1 ▸ Or.inl h10⟩)))
        · have hn1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2)
            (le_of_not_gt fun h => hopen (mem_ball_zero_iff.mpr h))
          let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hn1⟩
          exact Set.disjoint_left.mp hZbase_bdy ⟨q, ((G.C x).disc.agrees_boundary q).symm⟩ (Or.inl (Or.inr h10))
      · by_cases hopen : (u : Euc 2) ∈ OpenD2
        · rcases mem_iUnion.mp h11 with ⟨⟨j', _⟩, hj'⟩
          exact G.open_disj x u hopen (Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1,
            S1.stage1_thickening_eq x.1 ▸ Or.inr (mem_iUnion.mpr ⟨j', hj'⟩)⟩)))
        · have hn1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2)
            (le_of_not_gt fun h => hopen (mem_ball_zero_iff.mpr h))
          let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hn1⟩
          exact Set.disjoint_left.mp hZbase_bdy ⟨q, ((G.C x).disc.agrees_boundary q).symm⟩ (Or.inr h11)
    · exact Set.disjoint_left.mp hZbase_bdy hB hz
  -- Step 3: Build each branch `x : Idx` (splitting `g = 0` vs `1 ≤ g`), recording kept-base `Z_base x` avoidance!
  have hBranch_ex (x : Idx) :
      Nonempty { B : CdxUltra25WideBranchBodyData GN x //
        Disjoint (B.C'.disc.framing '' {p : StandardHandle | ∀ j : Fin B.g,
          (GN.glued ⟨x, B.puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2) - ((B.puncEquiv j).1 : Euc 2)‖}) (Z_base x) } := by
    let g : ℕ := (Sel.P x).card
    let eP : Fin g ≃ Sel.P x := (Sel.P x).equivFin.symm
    -- Thinning threshold 1: avoid `Z_base x` on `K_base x`
    obtain ⟨r_Zb, ρ_Zb, hrZb_lo, hrZb_lt1, hρZb0, hρZb1, hThin_Zb⟩ :=
      s2b_exists_thinNormal_disj_closed (G.C x) (hKbase_cl x) (hZbase_cl x)
        ((hKeep_disj_Zbase x).mono_left subset_union_left)
        ((hKeep_disj_Zbase x).mono_left subset_union_right)
    -- Thinning threshold 2: avoid own Stage-1 torus on `OpenD2` via `s2b_open_cap_disj_own_torus`
    set t_x := s2bParBranchTorusIdx x
    obtain ⟨r_ow, ρ_ow, _hrow_lo, hrow_lt1, hρow0, hρow1, hThin_twoWalls⟩ :=
      cdxUltra25_generic_open_base_twoWall_thresholds Qv hLift hCorner_pw outCaps S1 hClear hExt sep G x
    have hThin_ow {ρ' r₀ : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1)
        (hr0 : 0 < r₀) (hr1 : r₀ < 1) (hrle : r_ow ≤ r₀) (hρle : ρ' ≤ ρ_ow) :
        Disjoint (((G.C x).thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing ''
          {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
          ((S1.t x.1).torusMap t_x.2.1 '' modelPuncturedTorus4D) :=
      (hThin_twoWalls hρ'0 hρ'1 hr0 hr1 hrle hρle).mono_right subset_union_right
    have hThin_wall {ρ' r₀ : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1)
        (hr0 : 0 < r₀) (hr1 : r₀ < 1) (hrle : r_ow ≤ r₀) (hρle : ρ' ≤ ρ_ow) :
        Disjoint (((G.C x).thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing ''
          {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (v0AllCapBdy Qv) :=
      (hThin_twoWalls hρ'0 hρ'1 hr0 hr1 hrle hρle).mono_right subset_union_left
    -- Thinning threshold 3: avoid `⋃ j, outerShell (x, eP j)` on ALL of `ClosedD2` (for `s2b_pushed_punctured_cap_body_of_glued`!)
    obtain ⟨r_out, ρ_out, _hrout_lo, hrout_lt1, hρout0, hρout1, hThin_out⟩ :=
      s2b_exists_thinNormal_disj_closed (G.C x) isClosed_univ hAllOuter_cl
        (by rw [Set.disjoint_left]; rintro _ ⟨u, _, rfl⟩ hO
            rcases mem_iUnion.mp hO with ⟨p, hp⟩
            exact Set.disjoint_left.mp (GN.hOuter_disj_core p x) hp ⟨u, rfl⟩)
        (by rw [Set.disjoint_left]; rintro _ hB hO
            rcases mem_iUnion.mp hO with ⟨p, hp⟩
            exact Set.disjoint_left.mp (GN.hOuter_disj_bdy p x) hp hB)
    -- Thinning threshold 4: for each `j : Fin g`, avoid own `K_neck (x, eP j)` on `{r_H / 2 ≤ ‖u - u_j‖}`!
    have hKown_ex (j : Fin g) :
        ∃ (r_j ρ_j : ℝ), 1 / 2 ≤ r_j ∧ r_j < 1 ∧ 0 < ρ_j ∧ ρ_j ≤ 1 ∧
          ∀ {ρ' r₀ : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1),
            r_j ≤ r₀ → ρ' ≤ ρ_j →
            Disjoint (((G.C x).thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing ''
              {p : StandardHandle | Plan.r_H ⟨x, eP j⟩ / 2 ≤ ‖(p.1 : Euc 2) - ((eP j).1 : Euc 2)‖})
              (GN.glued ⟨x, eP j⟩).K_neck :=
      s2b_exists_thinNormal_disj_closed (G.C x)
        (isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm)
        (GN.glued ⟨x, eP j⟩).hK_compact.isClosed
        (GN.hKneck_disj_core_own_far ⟨x, eP j⟩).symm
        ((GN.hKneck_disj_zopen ⟨x, eP j⟩).mono_right
          (fun _ h => Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1, hBdy_T x h⟩)))).symm
    choose r_kj ρ_kj _hrkj_lo hrkj_lt1 hρkj0 _hρkj1 hThin_kj using hKown_ex
    -- Helper: shell torus clearances for any `p = ⟨x, eP j⟩` and `0 < ρ' ≤ GN.ρ_cap p`.
    have hTor_clear_all (j : Fin g) {ρ' : ℝ} (hρ'0 : 0 < ρ') (hρ'le : ρ' ≤ GN.ρ_cap ⟨x, eP j⟩) :
        let p : S2BPuncIdx Sel := ⟨x, eP j⟩
        let Tset : Set M := (GN.glued p).torusMap ρ' '' modelPuncturedTorus4D
        Disjoint Tset (S1.T x.1).stage.toThickened.thickening ∧
        Disjoint Tset (stage3WhitneyObstacle P Qv.Q.S.F') ∧
        (∀ l, l ≠ x.1 → Disjoint Tset (S1.T l).stage.toThickened.thickening) ∧
        Disjoint Tset ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf) ∧
        (∀ l, l ≠ x.1 → Disjoint Tset (Set.range (Qv.Q.S.outerCollar l).collarMap)) ∧
        Disjoint Tset (s2bLocalFillGropeUnion S1) ∧
        (∀ m, Disjoint Tset (Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
        Disjoint Tset (extra05E_crescentUnion Qv) ∧
        Disjoint Tset (v6StepDKbB Qv) := by
      intro p Tset
      have hsub := GN.hTorus_sub_neck_outer p hρ'0 hρ'le
      let tp := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
      have hReg := (W.regular p (GN.glued p).sgnV1).2.2.2.1.mono_left
        ((GN.hOuter_sub_shell p).trans (Set.image_mono swarmFullThickTorus4D_subset_openDom))
      have hSh_T (l : Qv.Q.S.κ) : Disjoint (GN.outerShell p) (S1.T l).stage.toThickened.thickening :=
        hReg.mono_right ((subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) l).trans
          (subset_union_right.trans subset_union_left))
      have hFix : Disjoint (GN.outerShell p) (cdxUltra25_fixedShellObs sep tp.1 tp.2.1) :=
        hReg.mono_right subset_union_right
      have hNo : Disjoint (GN.outerShell p) (v0Stage4Obs_noCapBdy Qv) :=
        hFix.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))
      have hSh_B : Disjoint (GN.outerShell p) (v6StepDKbB Qv) :=
        hReg.mono_right (subset_union_left.trans subset_union_left)
      have hSh_col (l : Qv.Q.S.κ) : Disjoint (GN.outerShell p) (Set.range (Qv.Q.S.outerCollar l).collarMap) := by
        by_cases hlt : l = tp.1
        · subst hlt
          refine Disjoint.mono_right (s2b_outerCollar_subset_closedHalf_union_retBase Qv S1 tp.1)
            (Disjoint.union_right
              (hNo.mono_right (fun _ h => Or.inl (Or.inr (mem_iUnion.mpr ⟨tp.1,h⟩))))
              (hFix.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inr h))))))
        · exact hFix.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inr (mem_iUnion.mpr ⟨⟨l,hlt⟩,h⟩)))))))
      have hK_col (l : Qv.Q.S.κ) : Disjoint (GN.glued p).K_neck (Set.range (Qv.Q.S.outerCollar l).collarMap) :=
        Disjoint.mono_right (s2b_outerCollar_subset_closedHalf_union_retBase Qv S1 l)
          (Disjoint.union_right
            ((GN.hKneck_disj_zopen p).mono_right fun _ h =>
              Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, h⟩))))))
            ((GN.hKneck_disj_zopen p).mono_right fun _ h =>
              Or.inl (Or.inl (mem_iUnion.mpr ⟨l, S1.stage1_thickening_eq l ▸ Or.inl h⟩))))
      have hK_B : Disjoint (GN.glued p).K_neck (v6StepDKbB Qv) :=
        (GN.hKneck_disj_zopen p).mono_right (fun _ h =>
          Or.inl (Or.inr (Or.inl (Or.inr (r2b_v6StepDKbB_subset_v0AllCapBdy Qv h)))))
      refine ⟨(Disjoint.union_left ((GN.hKneck_disj_zopen p).mono_right fun _ h => Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1, h⟩)))
          (hSh_T x.1)).mono_left hsub,
        (Disjoint.union_left ((GN.hKneck_disj_zopen p).mono_right fun _ h => Or.inl (Or.inr (Or.inl (Or.inl (Or.inl h)))))
          (hNo.mono_right (fun _ h => Or.inl (Or.inl h)))).mono_left hsub,
        fun l _ => (Disjoint.union_left ((GN.hKneck_disj_zopen p).mono_right fun _ h => Or.inl (Or.inl (mem_iUnion.mpr ⟨l, h⟩)))
          (hSh_T l)).mono_left hsub,
        ((Disjoint.union_left (hK_col x.1) (hSh_col x.1)).mono_right (Set.image_subset_range _ _)).mono_left hsub,
        fun l _ => (Disjoint.union_left (hK_col l) (hSh_col l)).mono_left hsub,
        (Disjoint.union_left (GN.hKneck_disj_localFill p)
          (hFix.mono_right (fun _ h => Or.inl (Or.inl (Or.inr h))))).mono_left hsub,
        fun m => (Disjoint.union_left (GN.hKneck_disj_MA1_exact p m)
          (hFix.mono_right (fun _ h => Or.inl (Or.inr (mem_iUnion.mpr ⟨m,h⟩))))).mono_left hsub,
        (Disjoint.union_left ((GN.hKneck_disj_zopen p).mono_right fun _ h => Or.inr h)
          (hFix.mono_right (fun _ h => Or.inr h))).mono_left hsub,
        (Disjoint.union_left hK_B hSh_B).mono_left hsub⟩
    -- Helper: body diameter at `extra05E_r1BodyRadius η_fill` via `05E_04B0.extra05E_sub25_bodyCarrier_small`.
    have hBody_diam {C' : SmoothCap4D (s2bParBdry x)} (hSub : Set.range C'.disc.framing ⊆ Set.range (G.C x).disc.framing)
        {ρ' : ℝ} (hρ'0 : 0 < ρ') (hρ'le : ∀ j : Fin g, ρ' ≤ GN.ρ_cap ⟨x, eP j⟩) :
        HasControlDiameter r (extra05E_r1BodyRadius η_fill)
          (C'.disc.framing '' {p : StandardHandle | ∀ j : Fin g,
              (GN.glued ⟨x, eP j⟩).r ≤ ‖(p.1 : Euc 2) - ((eP j).1 : Euc 2)‖} ∪
            ⋃ j : Fin g, (GN.glued ⟨x, eP j⟩).torusMap ρ' '' modelPuncturedTorus4D) := by
      have hCx_small : HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range (G.C x).disc.framing) := by
        rcases x with ⟨kx, ⟨jx | jx, hx⟩⟩
        · exact (sep.hCpar_small kx jx hx).1.mono (G.sub ⟨kx, ⟨.inl jx, hx⟩⟩)
        · exact (sep.hCpar_small kx jx hx).2.mono (G.sub ⟨kx, ⟨.inr jx, hx⟩⟩)
      let T_arm (j : Fin g) : Set M := GN.W_arm (Sel.partner x (eP j)).1
      let S_sh (j : Fin g) : Set M := cdxUltra25_widePlanTEnd Plan ⟨x, eP j⟩ (GN.glued ⟨x, eP j⟩).sgnV1 '' swarmFullThickTorus4D
      refine extra05E_sub25_bodyCarrier_small η_fill hCx_small (T_arm := T_arm) (S_shell := S_sh)
        (fun j => GN.hWarm_small _) (fun j => ((W.regular ⟨x,eP j⟩ (GN.glued ⟨x,eP j⟩).sgnV1).2.2.2.2.1).mono
          (Set.image_mono swarmFullThickTorus4D_subset_openDom))
        (fun j => ⟨(G.C x).disc.core (eP j).1, (G.C x).disc.range_core_subset ⟨(eP j).1, rfl⟩,
          GN.hWarm_sub _ ((G.C (Sel.partner x (eP j)).1).disc.range_core_subset
            ⟨(Sel.partner x (eP j)).2, (Sel.partner_hit x (eP j)).symm⟩)⟩)
        (fun j => ?_) ?_
      · set p : S2BPuncIdx Sel := ⟨x, eP j⟩
        set y := (Sel.partner p.1 p.2).1
        have hch0 : torusChordMap 0 ∈ swarmFullThickTorus4D := by
          have hcs : chordS1 0 = torusBaseE0 := by
            ext i; fin_cases i <;> simp [chordS1, torusBaseE0]
          have hc : torusChordMap (0 : Euc4) = torusThickMap torusBaseE0 torusBaseE0 0 := by
            unfold torusChordMap
            have h0 : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by ext i <;> fin_cases i <;> rfl
            rw [h0]; simp only [PiLp.zero_apply, hcs]
          rw [hc]
          exact ⟨torusBaseE0, torusBaseE0, 0, norm_torusBaseE0, norm_torusBaseE0, by simp, rfl⟩
        refine ⟨cdxUltra25_widePlanTEnd Plan p (GN.glued p).sgnV1 (torusChordMap 0), ?_, ⟨torusChordMap 0, hch0, rfl⟩⟩
        have hCenterEq : cdxUltra25_widePlanTEnd Plan p (GN.glued p).sgnV1 (torusChordMap 0) =
            s2bPlanTEnd Plan p (GN.glued p).sgnV1 (torusChordMap 0) := by
          unfold cdxUltra25_widePlanTEnd s2bPlanTEnd
          simp only [Function.comp_apply,hCaseA p]
          rw [cdxUltra25_widePinchedA_fixes_chord_ball (Plan.hp_params p) (GN.glued p).sgnV1 (by simp : ‖(0:Euc4)‖ ≤ 1/4)]
        rw [hCenterEq]
        have hhit := Plan.hS_hit p (GN.glued p).sgnV1
        have hGH := (Plan.tr y).hGH _ (Plan.hRay_hit_W p)
        have hu_mem : ‖Plan.r_hit p • rotAngle2D (Plan.τ_p p) torusAntiE0‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith only [Plan.hr_lo_ge y, Plan.hr_lo_r1 y, Plan.hr1_rcol p, Plan.hrcol_rhit p]),
            norm_rotAngle2D, norm_torusAntiE0, mul_one]
          exact (Plan.hrhit_lt1 p).le
        let u_hit : ClosedD2 := ⟨Plan.r_hit p • rotAngle2D (Plan.τ_p p) torusAntiE0, mem_closedBall_zero_iff.mpr hu_mem⟩
        have hEq : s2bPlanTEnd Plan p (GN.glued p).sgnV1 (torusChordMap 0) = (G.C y).disc.core u_hit := by
          change (S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1
            (s2bShellPinched y.2.1.isRight (Plan.τ_star p) (Plan.φ_star p) (Plan.s_star p)
              (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) (GN.glued p).sgnV1 (torusChordMap 0)) = _
          rw [hhit]
          exact hGH.trans ((G.C y).disc.extMap_eq (u_hit, ⟨0, mem_closedBall_self zero_le_one⟩))
        rw [hEq]; exact GN.hWarm_sub y ((G.C y).disc.range_core_subset ⟨u_hit, rfl⟩)
      · refine union_subset ((Set.image_subset_range _ _).trans (hSub.trans subset_union_left))
          (iUnion_subset fun j => ((GN.hTorus_sub_neck_outer ⟨x, eP j⟩ hρ'0 (hρ'le j)).trans
            (union_subset_union (GN.hKneck_Warm ⟨x, eP j⟩) (GN.hOuter_sub_shell ⟨x, eP j⟩))).trans
            ((subset_iUnion (fun l => T_arm l ∪ S_sh l) j).trans subset_union_right))
    -- Now split on `g = 0` (embedded) vs `1 ≤ g` (punctured)!
    by_cases hg0 : g = 0
    · have hEmpty : IsEmpty (Fin g) := ⟨fun j => Nat.not_lt_zero j.1 (hg0 ▸ j.2)⟩
      have hCore_inj : Set.InjOn (G.C x).disc.core Set.univ := fun u _ v _ hEq => by
        by_contra hne
        have hu : u ∉ Sel.P x := fun h => hEmpty.false (eP.symm ⟨u, h⟩)
        have hv : v ∉ Sel.P x := fun h => hEmpty.false (eP.symm ⟨v, h⟩)
        exact Sel.self_inj_off_P x u v hu hv hne hEq
      obtain ⟨r_inj, ρ_inj, _hrinj0, hrinj1, hρinj0, _hρinj1, hThinInj⟩ :=
        (G.C x).exists_thinNormal_injOn_punctured_v5 isClosed_univ hCore_inj
      let r₀ : ℝ := max (max r_Zb r_ow) r_inj
      let ρ' : ℝ := min (min ρ_Zb ρ_ow) ρ_inj
      have hr0_pos : 0 < r₀ := lt_of_lt_of_le (by linarith only [hrZb_lo]) ((le_max_left _ _).trans (le_max_left _ _))
      have hr0_lt1 : r₀ < 1 := max_lt (max_lt hrZb_lt1 hrow_lt1) hrinj1
      have hρ'0 : 0 < ρ' := lt_min (lt_min hρZb0 hρow0) hρinj0
      have hρ'1 : ρ' ≤ 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans hρZb1
      let C' : SmoothCap4D (s2bParBdry x) := (G.C x).thinNormal hρ'0 hρ'1 hr0_pos hr0_lt1
      have hSub_G : Set.range C'.disc.framing ⊆ Set.range (G.C x).disc.framing :=
        (G.C x).thinNormal_range_subset hρ'0 hρ'1 hr0_pos hr0_lt1
      have hZb_disj : Disjoint (Set.range C'.disc.framing) (Z_base x) := by
        have hEq : Set.range C'.disc.framing = C'.disc.framing '' {p : StandardHandle | p.1 ∈ K_base x} := by
          ext y; constructor
          · rintro ⟨p, rfl⟩; exact ⟨p, fun q => (hEmpty.false (eP.symm q)).elim, rfl⟩
          · rintro ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
        rw [hEq]
        exact hThin_Zb hρ'0 hρ'1 hr0_pos hr0_lt1 ((le_max_left _ _).trans (le_max_left _ _))
          ((min_le_left _ _).trans (min_le_left _ _))
      have hBody_eq_range :
          C'.disc.framing '' {p : StandardHandle | ∀ j : Fin g,
              (GN.glued ⟨x, eP j⟩).r ≤ ‖(p.1 : Euc 2) - ((eP j).1 : Euc 2)‖} ∪
            ⋃ j : Fin g, (GN.glued ⟨x, eP j⟩).torusMap ρ' '' modelPuncturedTorus4D =
          Set.range C'.disc.framing := by
        ext y; constructor
        · rintro (⟨p, _, rfl⟩ | hU)
          · exact ⟨p, rfl⟩
          · rcases mem_iUnion.mp hU with ⟨j, _⟩; exact (hEmpty.false j).elim
        · rintro ⟨p, rfl⟩; exact Or.inl ⟨p, fun j => (hEmpty.false j).elim, rfl⟩
      refine ⟨⟨{
        C' := C', hSub_G := hSub_G, g := g, puncEquiv := eP, ρ_x := ρ', hρx0 := hρ'0
        hρx_le := fun j => (hEmpty.false j).elim
        hu_in := fun j => (hEmpty.false j).elim
        hu_disj := fun j => (hEmpty.false j).elim
        hC_inj := (hThinInj hρ'0 hρ'1 hr0_pos hr0_lt1 (le_max_right _ _) (min_le_right _ _)).mono (by
          rintro _ ⟨p, _, rfl⟩; exact ⟨p, trivial, rfl⟩)
        hseam_glue := fun j => (hEmpty.false j).elim
        hbase_inter_torus := fun j => (hEmpty.false j).elim
        hseam_open := fun j => (hEmpty.false j).elim
        bA := fun j => (hEmpty.false j).elim
        bB := fun j => (hEmpty.false j).elim
        hbA_eq := fun j => (hEmpty.false j).elim
        hbB_eq := fun j => (hEmpty.false j).elim
        bodyEnv := _
        hBody_eq := rfl
        hBody_cpt := hBody_eq_range ▸ isCompact_range C'.disc.framing.continuous
        hBody_small := hBody_diam hSub_G hρ'0 (fun j => (hEmpty.false j).elim)
        hC_open_lower := by
          rw [S1.stage1_thickening_eq x.1]
          refine Disjoint.union_right
            (hZb_disj.mono (Set.image_subset_range _ _) (fun _ h => Or.inl (Or.inr h)))
            (disjoint_iUnion_right.mpr fun j' => ?_)
          by_cases hj : j' = t_x.2.1
          · subst hj
            exact (hThin_ow hρ'0 hρ'1 hr0_pos hr0_lt1 ((le_max_right _ _).trans (le_max_left _ _))
              ((min_le_left _ _).trans (min_le_right _ _))).mono_left (Set.image_mono (by exact fun _ h => h.1))
          · exact hZb_disj.mono (Set.image_subset_range _ _)
              (fun _ h => Or.inr (mem_iUnion.mpr ⟨⟨j', hj⟩, h⟩))
        htor_lower := fun j => (hEmpty.false j).elim
        htor_K := fun j => (hEmpty.false j).elim
        htor_pw := fun j => (hEmpty.false j).elim
        hBody_clear_foreign_stage1 := fun l hne => hBody_eq_range ▸
          hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hne⟩, h⟩))))
        hBody_clear_ownCollar := hBody_eq_range ▸
          hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h)))))
        hBody_clear_foreignCollar := fun l hne => hBody_eq_range ▸
          hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨l, hne⟩, h⟩))))))
        hBody_clear_localFill := hBody_eq_range ▸
          hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
        hBody_clear_MA1_exact := fun m => hBody_eq_range ▸
          hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, h⟩)))))))))
        hBody_clear_crescent := hBody_eq_range ▸
          hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
        hBody_clear_thinB := hBody_eq_range ▸
          hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
        hBody_clear_whitObs := hBody_eq_range ▸ C'.disc.disjoint_K
        hBase_clear_ext := hZb_disj.mono (Set.image_subset_range _ _)
          (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inl (fun hu => hu.2 h)))))))))))
        hC_open_capBdy :=
          (hThin_wall hρ'0 hρ'1 hr0_pos hr0_lt1 ((le_max_right _ _).trans (le_max_left _ _))
            ((min_le_left _ _).trans (min_le_right _ _))).mono_left (Set.image_mono (by exact fun _ h => h.1))
        hOpenBody_clear_bB := Disjoint.union_left
          ((hThin_wall hρ'0 hρ'1 hr0_pos hr0_lt1 ((le_max_right _ _).trans (le_max_left _ _))
            ((min_le_left _ _).trans (min_le_right _ _))).mono (Set.image_mono (by exact fun _ h => h.1))
              (r2b_v6StepDKbB_subset_v0AllCapBdy Qv))
          (disjoint_iUnion_left.mpr fun j => (hEmpty.false j).elim) },
        hZb_disj.mono_left (Set.image_subset_range _ _)⟩⟩
    · -- Punctured case `1 ≤ g`!
      have hg1 : 1 ≤ g := Nat.one_le_iff_ne_zero.mpr hg0
      have hFin_ne : (Finset.univ : Finset (Fin g)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hg1⟩⟩
      let r_ext : ℝ := max (max (max r_Zb r_ow) r_out) (Finset.univ.sup' hFin_ne r_kj)
      let ρ_ext : ℝ := min (min (min ρ_Zb ρ_ow) ρ_out)
        (min (Finset.univ.inf' hFin_ne ρ_kj) (Finset.univ.inf' hFin_ne fun j => GN.ρ_cap ⟨x, eP j⟩))
      have hrext0 : 0 < r_ext :=
        lt_of_lt_of_le (by linarith only [hrZb_lo]) (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
      have hrext1 : r_ext < 1 := max_lt (max_lt (max_lt hrZb_lt1 hrow_lt1) hrout_lt1)
        ((Finset.sup'_lt_iff hFin_ne).mpr fun j _ => hrkj_lt1 j)
      have hρext0 : 0 < ρ_ext := lt_min (lt_min (lt_min hρZb0 hρow0) hρout0)
        (lt_min ((Finset.lt_inf'_iff hFin_ne).mpr fun j _ => hρkj0 j)
          ((Finset.lt_inf'_iff hFin_ne).mpr fun j _ => GN.hρcap0 ⟨x, eP j⟩))
      have hρext1 : ρ_ext ≤ 1 := (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans hρZb1
      have hρext_cap (j : Fin g) : ρ_ext ≤ GN.ρ_cap ⟨x, eP j⟩ :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j)))
      obtain ⟨ρ', r₀, hρ'0, hρ'1, hr0, hr1, hr_ext_le, hρ_ext_le, _hρ_max, hu_in, hC_inj,
          hseam_glue, hbase_inter, hseam_open⟩ :=
        s2b_pushed_punctured_cap_body_of_glued (G.C x) hg1 (fun j => ((eP j).1 : Euc 2))
          (fun j => GN.glued ⟨x, eP j⟩)
          (fun j => Plan.hrH_in ⟨x, eP j⟩)
          (fun j₁ j₂ hne => GN.hr_gap x (eP j₁) (eP j₂) (fun h => hne (eP.injective h)))
          (fun u hu v hv hEq => by
            by_contra hne
            have huP : u ∉ Sel.P x := fun h => hu (eP.symm ⟨u, h⟩) (congrArg (fun q : Sel.P x => q.1.1) (eP.apply_symm_apply ⟨u, h⟩)).symm
            have hvP : v ∉ Sel.P x := fun h => hv (eP.symm ⟨v, h⟩) (congrArg (fun q : Sel.P x => q.1.1) (eP.apply_symm_apply ⟨v, h⟩)).symm
            exact Sel.self_inj_off_P x u v huP hvP hne hEq)
          hrext0 hrext1 hρext0 hρext1
          (fun hρ0 hρ1 h0 h1 hrle hρle j =>
            (hThin_kj j hρ0 hρ1 h0 h1
              ((Finset.le_sup' r_kj (Finset.mem_univ j)).trans ((le_max_right _ _).trans hrle))
              (hρle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ j)))))).mono_left
              (Set.image_mono fun (p : StandardHandle) (h : Plan.r_H ⟨x, eP j⟩ / 2 < ‖(p.1 : Euc 2) - ((eP j).1 : Euc 2)‖) => h.le))
          (fun hρ0 hρ1 h0 h1 hrle hρle j =>
            (hThin_out hρ0 hρ1 h0 h1
              (((le_max_right _ _).trans (le_max_left _ _)).trans hrle)
              (hρle.trans ((min_le_left _ _).trans (min_le_right _ _)))).mono
              (by rintro _ ⟨p, rfl⟩; exact ⟨p, trivial, rfl⟩)
              (fun pt hpt => mem_iUnion.mpr ⟨⟨x, eP j⟩, by
                rw [GN.hOuter_eq ⟨x, eP j⟩]
                rcases hpt with hFar | ⟨_, ⟨w, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩
                · exact Or.inl hFar
                · exact Or.inr ⟨torusChordMap w, ⟨w, ⟨h1, h2, h3.trans (hρle.trans (hρext_cap j))⟩, rfl⟩, rfl⟩⟩))
      let C' : SmoothCap4D (s2bParBdry x) := (G.C x).thinNormal hρ'0 hρ'1 hr0 hr1
      have hSub_G : Set.range C'.disc.framing ⊆ Set.range (G.C x).disc.framing :=
        (G.C x).thinNormal_range_subset hρ'0 hρ'1 hr0 hr1
      have hρ'_cap (j : Fin g) : ρ' ≤ GN.ρ_cap ⟨x, eP j⟩ := hρ_ext_le.trans (hρext_cap j)
      have hZb_disj : Disjoint
          (C'.disc.framing '' {p : StandardHandle | ∀ j : Fin g,
            (GN.glued ⟨x, eP j⟩).r ≤ ‖(p.1 : Euc 2) - ((eP j).1 : Euc 2)‖}) (Z_base x) := by
        refine (hThin_Zb hρ'0 hρ'1 hr0 hr1
          ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hr_ext_le)
          (hρ_ext_le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)))).mono_left ?_
        refine Set.image_mono fun p hp q => ?_
        have h := hp (eP.symm q); rwa [eP.apply_symm_apply] at h
      have hBdy_ex (j : Fin g) := s2b_framedDiskBoundary_of_glued
        ((GN.glued ⟨x, eP j⟩).htor_open hρ'0 ((hρ'_cap j).trans (GN.hρcap_le_max _)))
        ((GN.glued ⟨x, eP j⟩).htor_dom hρ'0 ((hρ'_cap j).trans (GN.hρcap_le_max _)))
        ((GN.glued ⟨x, eP j⟩).htor_cd hρ'0 ((hρ'_cap j).trans (GN.hρcap_le_max _)))
        ((GN.glued ⟨x, eP j⟩).htor_bij hρ'0 ((hρ'_cap j).trans (GN.hρcap_le_max _)))
        ((GN.glued ⟨x, eP j⟩).htor_inj hρ'0 ((hρ'_cap j).trans (GN.hρcap_le_max _)))
        (hTor_clear_all j hρ'0 (hρ'_cap j)).2.1
      choose bA bB hbA_eq hbB_eq using hBdy_ex
      have hBase_cpt : IsCompact (C'.disc.framing '' {p : StandardHandle | ∀ j : Fin g,
          (GN.glued ⟨x, eP j⟩).r ≤ ‖(p.1 : Euc 2) - ((eP j).1 : Euc 2)‖}) := by
        have hcl : IsClosed {p : StandardHandle | ∀ j : Fin g,
            (GN.glued ⟨x, eP j⟩).r ≤ ‖(p.1 : Euc 2) - ((eP j).1 : Euc 2)‖} := by
          have hEq : {p : StandardHandle | ∀ j : Fin g,
              (GN.glued ⟨x, eP j⟩).r ≤ ‖(p.1 : Euc 2) - ((eP j).1 : Euc 2)‖} =
              ⋂ j : Fin g, {p : StandardHandle | (GN.glued ⟨x, eP j⟩).r ≤ ‖(p.1 : Euc 2) - ((eP j).1 : Euc 2)‖} := by
            ext p; simp
          rw [hEq]
          exact isClosed_iInter fun j =>
            isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
        exact hcl.isCompact.image C'.disc.framing.continuous
      have hTor_cpt (j : Fin g) : IsCompact ((GN.glued ⟨x, eP j⟩).torusMap ρ' '' modelPuncturedTorus4D) :=
        s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          (((GN.glued ⟨x, eP j⟩).htor_cd hρ'0 ((hρ'_cap j).trans (GN.hρcap_le_max _))).continuousOn.mono
            ((GN.glued ⟨x, eP j⟩).htor_dom hρ'0 ((hρ'_cap j).trans (GN.hρcap_le_max _))))
      refine ⟨⟨{
        C' := C', hSub_G := hSub_G, g := g, puncEquiv := eP, ρ_x := ρ', hρx0 := hρ'0
        hρx_le := hρ'_cap, hu_in := hu_in
        hu_disj := fun j₁ j₂ hne => GN.hr_gap x (eP j₁) (eP j₂) (fun h => hne (eP.injective h))
        hC_inj := hC_inj, hseam_glue := hseam_glue, hbase_inter_torus := hbase_inter, hseam_open := hseam_open
        bA := bA, bB := bB, hbA_eq := hbA_eq, hbB_eq := hbB_eq
        bodyEnv := _, hBody_eq := rfl
        hBody_cpt := hBase_cpt.union (isCompact_iUnion hTor_cpt)
        hBody_small := hBody_diam hSub_G hρ'0 hρ'_cap
        hC_open_lower := by
          rw [S1.stage1_thickening_eq x.1]
          refine Disjoint.union_right
            (hZb_disj.mono (Set.image_mono (by exact fun _ h => h.2)) (fun _ h => Or.inl (Or.inr h)))
            (disjoint_iUnion_right.mpr fun j' => ?_)
          by_cases hj : j' = t_x.2.1
          · subst hj
            exact (hThin_ow hρ'0 hρ'1 hr0 hr1
              ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hr_ext_le)
              (hρ_ext_le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)))).mono_left
              (Set.image_mono (by exact fun _ h => h.1))
          · exact hZb_disj.mono (Set.image_mono (by exact fun _ h => h.2))
              (fun _ h => Or.inr (mem_iUnion.mpr ⟨⟨j', hj⟩, h⟩))
        htor_lower := fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).1
        htor_K := fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).2.1
        htor_pw := fun j₁ j₂ hne => by
          have hpne : (⟨x, eP j₁⟩ : S2BPuncIdx Sel) ≠ ⟨x, eP j₂⟩ := fun h => hne (eP.injective (eq_of_heq (Sigma.mk.inj h).2))
          refine (Disjoint.union_left
            (Disjoint.union_right (GN.hKneck_pw hpne) (GN.hKneck_disj_outer_ne _ _ hpne))
            (Disjoint.union_right (GN.hKneck_disj_outer_ne _ _ hpne.symm).symm (GN.hOuter_pw hpne))).mono
            (GN.hTorus_sub_neck_outer _ hρ'0 (hρ'_cap j₁)) (GN.hTorus_sub_neck_outer _ hρ'0 (hρ'_cap j₂))
        hBody_clear_foreign_stage1 := fun l hne => Disjoint.union_left
          (hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hne⟩, h⟩)))))
          (disjoint_iUnion_left.mpr fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).2.2.1 l hne)
        hBody_clear_ownCollar := Disjoint.union_left
          (hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h))))))
          (disjoint_iUnion_left.mpr fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).2.2.2.1)
        hBody_clear_foreignCollar := fun l hne => Disjoint.union_left
          (hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨l, hne⟩, h⟩)))))))
          (disjoint_iUnion_left.mpr fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).2.2.2.2.1 l hne)
        hBody_clear_localFill := Disjoint.union_left
          (hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
          (disjoint_iUnion_left.mpr fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).2.2.2.2.2.1)
        hBody_clear_MA1_exact := fun m => Disjoint.union_left
          (hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, h⟩))))))))))
          (disjoint_iUnion_left.mpr fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).2.2.2.2.2.2.1 m)
        hBody_clear_crescent := Disjoint.union_left
          (hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
          (disjoint_iUnion_left.mpr fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).2.2.2.2.2.2.2.1)
        hBody_clear_thinB := Disjoint.union_left
          (hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
          (disjoint_iUnion_left.mpr fun j => ((hTor_clear_all j hρ'0 (hρ'_cap j)).2.2.2.2.2.2.2.2).mono_right hThinB_sub)
        hBody_clear_whitObs := Disjoint.union_left
          (C'.disc.disjoint_K.mono_left (Set.image_subset_range _ _))
          (disjoint_iUnion_left.mpr fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).2.1)
        hBase_clear_ext := hZb_disj.mono_right
          (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inl (fun hu => hu.2 h)))))))))))
        hC_open_capBdy :=
          (hThin_wall hρ'0 hρ'1 hr0 hr1
              ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hr_ext_le)
              (hρ_ext_le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)))).mono_left
              (Set.image_mono (by exact fun _ h => h.1))
        hOpenBody_clear_bB := Disjoint.union_left
          ((hThin_wall hρ'0 hρ'1 hr0 hr1
              ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hr_ext_le)
              (hρ_ext_le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)))).mono
              (Set.image_mono (by exact fun _ h => h.1)) (r2b_v6StepDKbB_subset_v0AllCapBdy Qv))
          (disjoint_iUnion_left.mpr fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).2.2.2.2.2.2.2.2) }, hZb_disj⟩⟩
  -- Step 4: Package global `CdxUltra25WideBodyData` with global pairwise disjointness & local finiteness!
  let branch (x : Idx) : CdxUltra25WideBranchBodyData GN x := (Classical.choice (hBranch_ex x)).1
  have hBase_Zb (x : Idx) :
      Disjoint ((branch x).C'.disc.framing '' {p : StandardHandle | ∀ j : Fin (branch x).g,
        (GN.glued ⟨x, (branch x).puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2) - (((branch x).puncEquiv j).1 : Euc 2)‖})
        (Z_base x) := (Classical.choice (hBranch_ex x)).2
  have hBody_pw : Pairwise (Disjoint on fun x : Idx => (branch x).bodyEnv) := by
    intro x₁ x₂ hne
    dsimp only [Function.onFun]
    rw [(branch x₁).hBody_eq, (branch x₂).hBody_eq]
    have hB1_U : (branch x₁).C'.disc.framing '' {p : StandardHandle | ∀ j : Fin (branch x₁).g,
        (GN.glued ⟨x₁, (branch x₁).puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2) - (((branch x₁).puncEquiv j).1 : Euc 2)‖} ⊆
        U_base x₁ := fun y hy => by
      by_contra hnot; exact Set.disjoint_left.mp (hBase_Zb x₁) hy
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hnot))))))))))
    have hB2_U : (branch x₂).C'.disc.framing '' {p : StandardHandle | ∀ j : Fin (branch x₂).g,
        (GN.glued ⟨x₂, (branch x₂).puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2) - (((branch x₂).puncEquiv j).1 : Euc 2)‖} ⊆
        U_base x₂ := fun y hy => by
      by_contra hnot; exact Set.disjoint_left.mp (hBase_Zb x₂) hy
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hnot))))))))))
    refine Disjoint.union_left
      (Disjoint.union_right ((hUbase_pw hne).mono hB1_U hB2_U)
        (disjoint_iUnion_right.mpr fun j₂ => ?_))
      (disjoint_iUnion_left.mpr fun j₁ => Disjoint.union_right ?_
        (disjoint_iUnion_right.mpr fun j₂ => ?_))
    · let p₂ : S2BPuncIdx Sel := ⟨x₂, (branch x₂).puncEquiv j₂⟩
      have hKsub : (GN.glued p₂).K_neck ⊆ Z_base x₁ := fun _ h =>
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨p₂, hne.symm⟩, h⟩)))))))))
      have hOsub : GN.outerShell p₂ ⊆ Z_base x₁ := fun _ h =>
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨p₂, h⟩))))))))))
      refine (Disjoint.union_right ((hBase_Zb x₁).mono_right hKsub)
        ((hBase_Zb x₁).mono_right hOsub)).mono_right
        (GN.hTorus_sub_neck_outer p₂ (branch x₂).hρx0 ((branch x₂).hρx_le j₂))
    · let p₁ : S2BPuncIdx Sel := ⟨x₁, (branch x₁).puncEquiv j₁⟩
      have hKsub : (GN.glued p₁).K_neck ⊆ Z_base x₂ := fun _ h =>
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨p₁, hne⟩, h⟩)))))))))
      have hOsub : GN.outerShell p₁ ⊆ Z_base x₂ := fun _ h =>
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨p₁, h⟩))))))))))
      refine (Disjoint.union_right ((hBase_Zb x₂).mono_right hKsub)
        ((hBase_Zb x₂).mono_right hOsub)).symm.mono_left
        (GN.hTorus_sub_neck_outer p₁ (branch x₁).hρx0 ((branch x₁).hρx_le j₁))
    · let p₁ : S2BPuncIdx Sel := ⟨x₁, (branch x₁).puncEquiv j₁⟩
      let p₂ : S2BPuncIdx Sel := ⟨x₂, (branch x₂).puncEquiv j₂⟩
      have hpne : p₁ ≠ p₂ := fun h => hne (congrArg Sigma.fst h)
      refine (Disjoint.union_left
        (Disjoint.union_right (GN.hKneck_pw hpne) (GN.hKneck_disj_outer_ne p₁ p₂ hpne))
        (Disjoint.union_right (GN.hKneck_disj_outer_ne p₂ p₁ hpne.symm).symm (GN.hOuter_pw hpne))).mono
        (GN.hTorus_sub_neck_outer p₁ (branch x₁).hρx0 ((branch x₁).hρx_le j₁))
        (GN.hTorus_sub_neck_outer p₂ (branch x₂).hρx0 ((branch x₂).hρx_le j₂))
  have hBody_lf : LocallyFinite (fun x : Idx => (branch x).bodyEnv) := by
    refine s2b_lf_of_finite_fiber_and_control P.continuous_r P.proper_r
      (fun x : Idx => x.1) (fun k => ?_) (s2b_stage1_thickening_lf S1)
      (fun x => ?_) (fun x => (branch x).hBody_small)
    · let f : {i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus //
          S1.isParTorus k ((Sum.elim id id i).cast (sep.hG_eq k))} → Idx := fun p => ⟨k, p⟩
      refine (Set.finite_range f).subset ?_
      rintro ⟨k', p⟩ hk'; change k' = k at hk'; subst hk'; exact ⟨p, rfl⟩
    · refine ⟨(s2bParBdry x).map extra05E_baseAttPt, ?_, hBdy_T x ⟨extra05E_baseAttPt, rfl⟩⟩
      rw [(branch x).hBody_eq]; left
      refine ⟨extra05E_baseAttPt.1, fun j => ?_, (branch x).C'.disc.agrees_boundary extra05E_baseAttPt⟩
      have h1 : ‖(extra05E_baseAttPt.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp extra05E_baseAttPt.2
      have htri := norm_sub_norm_le (extra05E_baseAttPt.1.1 : Euc 2) (((branch x).puncEquiv j).1 : Euc 2)
      linarith only [htri, h1, (branch x).hu_in j]
  exact ⟨{
    branch := branch
    hBody_pw := hBody_pw
    hBody_lf := hBody_lf
    hBody_union_cl := hBody_lf.isClosed_iUnion fun x => (branch x).hBody_cpt.isClosed }⟩


#print axioms cdxUltra25_exists_wideBodyData
end Poincare4DModern.Core
