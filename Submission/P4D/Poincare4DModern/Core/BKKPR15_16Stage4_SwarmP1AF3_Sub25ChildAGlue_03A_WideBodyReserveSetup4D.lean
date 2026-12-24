import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_27_WideBodyInterface4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_22_WideCaseAGlueAdapter4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_11_TwoWallOpenBase4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_12_ParallelSeamClosedClear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2C2_GlobalBodyFamily4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Sub2.5 Concrete Case-A `ChildA` Gluing — Module 03A: Corridor-Reserved Kept-Base Setup
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_03A_WideBodyReserveSetup4D`)

Prepares the pairwise-disjoint Voronoi neighborhoods `U_base x` and closed kept-base obstacles
`Z_base x` for `CdxUltra25WideBodyData`, intersecting `U_base x` with the complement of an
arbitrary closed corridor obstacle `Z_obs` disjoint from `cdxUltra25_genericCoreSeamUnion G`.
This ensures every subsequently thinned kept base `C'_x '' K_base x` avoids `Z_obs` without
pre-thinning `G` or shifting `G.r_col`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Bundled kept-base Voronoi neighborhoods and closed obstacles incorporating `Z_obs`. -/
structure Sub25ChildAGlueWideBodyBaseSetup
    {η η_cap η_pre2 η_sep η_tor η_branch η_arm : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (V : S2BParTorusVoronoiData η_tor Qv hLift S1)
    (ρ_B : Qv.Q.S.κ → ℝ)
    (W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B)
    (GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W)
    (Z_obs : Set M) where
  K_base : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Set ClosedD2
  hKbase_eq : ∀ x, K_base x =
    {u : ClosedD2 | ∀ p : Sel.P x, (GN.glued ⟨x, p⟩).r ≤ ‖(u : Euc 2) - (p.1 : Euc 2)‖}
  hKbase_cl : ∀ x, IsClosed (K_base x)
  U_base : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Set M
  hUbase_open : ∀ x, IsOpen (U_base x)
  hUbase_pw : Pairwise (Disjoint on U_base)
  hUbase_disj_ext : ∀ x, Disjoint (U_base x) (SwarmV5Close.v5cStage1ExtObstacle S1 x.1)
  hUbase_disj_obs : ∀ x, Disjoint (U_base x) Z_obs
  hAllOuter_cl : IsClosed (⋃ p : S2BPuncIdx Sel, GN.outerShell p)
  Z_base : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Set M
  hZbase_eq : ∀ x, Z_base x =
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
  hZbase_cl : ∀ x, IsClosed (Z_base x)
  hKeep_disj_Zbase : ∀ x,
    Disjoint ((G.C x).disc.core '' K_base x ∪ Set.range (s2bParBdry x).map) (Z_base x)
  hBdy_T : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
    Set.range (s2bParBdry x).map ⊆ (S1.T x.1).stage.toThickened.thickening

theorem sub25ChildAGlue_exists_wideBodyBaseSetup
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
    (Z_obs : Set M) (hZobs_cl : IsClosed Z_obs)
    (hZobs_core : Disjoint Z_obs (cdxUltra25_genericCoreSeamUnion G)) :
    Nonempty (Sub25ChildAGlueWideBodyBaseSetup Qv hLift S1 sep G Sel V ρ_B W GN Z_obs) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  have hBdy_tor (x : Idx) :
      Set.range (s2bParBdry x).map ⊆
        (S1.t x.1).torusMap (s2bParBranchTorusIdx x).2.1 '' modelPuncturedTorus4D := by
    rintro _ ⟨q, rfl⟩
    rcases x with ⟨kx, ⟨jx | jx, hx⟩⟩
    · exact ⟨torusBasisAMap q, s2bCollarOutPt_mem_model false q, rfl⟩
    · exact ⟨torusBasisBMap q, s2bCollarOutPt_mem_model true q, rfl⟩
  have hBdy_T (x : Idx) : Set.range (s2bParBdry x).map ⊆ (S1.T x.1).stage.toThickened.thickening := fun y hy =>
    S1.stage1_thickening_eq x.1 ▸ Or.inr (mem_iUnion.mpr ⟨(s2bParBranchTorusIdx x).2.1, hBdy_tor x hy⟩)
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
  let K_base (x : Idx) : Set ClosedD2 :=
    {u : ClosedD2 | ∀ p : Sel.P x, (GN.glued ⟨x, p⟩).r ≤ ‖(u : Euc 2) - (p.1 : Euc 2)‖}
  have hKbase_cl (x : Idx) : IsClosed (K_base x) := by
    have hEq : K_base x = ⋂ p : Sel.P x, {u : ClosedD2 | (GN.glued ⟨x, p⟩).r ≤ ‖(u : Euc 2) - (p.1 : Euc 2)‖} := by
      ext u; simp [K_base]
    rw [hEq]
    exact isClosed_iInter fun p => isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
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
  let U_base (x : Idx) : Set M := (U_vor x ∩ (SwarmV5Close.v5cStage1ExtObstacle S1 x.1)ᶜ) ∩ Z_obsᶜ
  have hKeep_ext (x : Idx) : Disjoint (KeepCoreBdy x) (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) :=
    Disjoint.union_left
      ((G.core_disj x).mono (Set.image_subset_range _ _) subset_union_left)
      (cdxUltra25_parallel_seam_disj_stage1Ext hClear.2.2.1 x)
  have hKeep_obs (x : Idx) : Disjoint (KeepCoreBdy x) Z_obs :=
    hZobs_core.symm.mono_left (fun _ hp => mem_iUnion.mpr ⟨x, by
      rcases hp with h | h
      · exact Or.inl (Set.image_subset_range _ _ h)
      · exact Or.inr h⟩)
  have hUbase_open (x : Idx) : IsOpen (U_base x) :=
    ((hUvor_open x).inter (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 x.1).isOpen_compl).inter hZobs_cl.isOpen_compl
  have hUbase_sub (x : Idx) : KeepCoreBdy x ⊆ U_base x := fun _ h =>
    ⟨⟨hUvor_sub x h, Set.disjoint_left.mp (hKeep_ext x) h⟩, Set.disjoint_left.mp (hKeep_obs x) h⟩
  have hUbase_pw : Pairwise (Disjoint on U_base) := fun _ _ hne =>
    (hUvor_pw hne).mono (inter_subset_left.trans inter_subset_left) (inter_subset_left.trans inter_subset_left)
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
          rcases mem_iUnion.mp h7 with ⟨m, q, _, hqEq⟩; exact mem_iUnion.mpr ⟨m, Or.inr ⟨q, hqEq⟩⟩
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
  exact ⟨{
    K_base := K_base, hKbase_eq := fun _ => rfl, hKbase_cl := hKbase_cl
    U_base := U_base, hUbase_open := hUbase_open, hUbase_pw := hUbase_pw
    hUbase_disj_ext := fun x => Set.disjoint_left.mpr fun _ hu he => hu.1.2 he
    hUbase_disj_obs := fun x => Set.disjoint_left.mpr fun _ hu ho => hu.2 ho
    hAllOuter_cl := hAllOuter_cl, Z_base := Z_base, hZbase_eq := fun _ => rfl
    hZbase_cl := hZbase_cl, hKeep_disj_Zbase := hKeep_disj_Zbase, hBdy_T := hBdy_T }⟩

#print axioms Poincare4DModern.Core.sub25ChildAGlue_exists_wideBodyBaseSetup

end Poincare4DModern.Core
