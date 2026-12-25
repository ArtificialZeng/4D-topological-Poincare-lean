import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2C2_GlobalBodyFamily4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_11_TwoWallOpenBase4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_12_ParallelSeamClosedClear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_02_PointwiseRound1Assembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_07C_DirectV3BStage2Handoff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_04_EnrichedV3BControlledSupplyToHP1A_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
A branch with no selected punctures can be embedded even in a mixed
selection. Arbitrary closed dynamic obstacles can be imposed before
normal thinning, provided the original branch core and entire framed
attaching rim already avoid them.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

set_option maxHeartbeats 3000000 in
/-- Build an embedded original zero-selection branch in the complement of
a closed dynamic obstacle (e.g. all the other already constructed bodies
and caps). The original core and complete attaching frame are retained. -/
theorem cdxSolUltra_emptyBranch_embedded_avoiding_closed
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hExt : V0Stage1ExtClear S1)
    (Sel : Extra05EPunctureSelection G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hEmpty : Sel.P x = ∅)
    (Zextra : Set M) (hZextra : IsClosed Zextra)
    (hExtraCore : Disjoint (Set.range (G.C x).disc.core) Zextra)
    (hExtraBdy : Disjoint (Set.range (extra05E_sub25_parBdry x).map) Zextra) :
    ∃ E : Extra05ESub25EmbeddedBody G x,
      Disjoint (Set.range E.C.disc.framing) Zextra ∧
      (∀ u, E.C.disc.core u = (G.C x).disc.core u) ∧
      Disjoint (E.C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (v0AllCapBdy Qv) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  have hnotP (u : ClosedD2) : u ∉ Sel.P x := by rw [hEmpty]; exact Finset.notMem_empty _
  have hBdy_tor (x : Idx) :
      Set.range (extra05E_sub25_parBdry x).map ⊆
        (S1.t x.1).torusMap (s2bParBranchTorusIdx x).2.1 '' modelPuncturedTorus4D := by
    rintro _ ⟨q, rfl⟩
    rcases x with ⟨kx, ⟨jx | jx, hx⟩⟩
    · exact ⟨torusBasisAMap q, s2bCollarOutPt_mem_model false q, rfl⟩
    · exact ⟨torusBasisBMap q, s2bCollarOutPt_mem_model true q, rfl⟩
  have hBdyExt (x : Idx) := cdxUltra25_parallel_seam_disj_stage1Ext hClear.2.2.1 x
  have hOpen := cdxUltra25_generic_open_base_twoWall_thresholds Qv hLift
    hFull.cornerChart_imgBall_pairwise_disjoint outCaps S1 hClear hExt sep G
  have hBdy_T (x : Idx) : Set.range (extra05E_sub25_parBdry x).map ⊆ (S1.T x.1).stage.toThickened.thickening :=
    fun y hy => S1.stage1_thickening_eq x.1 ▸ Or.inr (mem_iUnion.mpr ⟨(s2bParBranchTorusIdx x).2.1, hBdy_tor x hy⟩)
  have hBdy_disj_ret (x : Idx) : Disjoint (Set.range (extra05E_sub25_parBdry x).map) (S1.B.swarmRetainedBase S1.ρ x.1) := by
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
  let R (x : Idx) : Set M := S1.B.swarmRetainedBase S1.ρ x.1 ∪
    ⋃ j' : {j' : Fin (S1.C x.1).g // j' ≠ (s2bParBranchTorusIdx x).2.1},
      (S1.t x.1).torusMap j'.1 '' modelPuncturedTorus4D
  let Z (x : Idx) : Set M := Zextra ∪ extra05E_sub25_Zcore sep x ∪ extra05E_crescentUnion Qv ∪ R x
  have hR_cl (x : Idx) : IsClosed (R x) :=
    (s2b_isCompact_swarmRetainedBase S1 x.1).isClosed.union (isClosed_iUnion_of_finite fun j' =>
      (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((S1.t x.1).htor_cd j'.1).continuousOn.mono ((S1.t x.1).htor_dom j'.1))).isClosed)
  have hZ_cl (x : Idx) : IsClosed (Z x) :=
    (((hZextra.union
      ((SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 x.1).union (extra05E_isClosed_iUnion_MA1_exactDualCore sep))).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)).union (hR_cl x))
  have hR_sub (x : Idx) : R x ⊆ (S1.T x.1).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq x.1]
    intro a ha
    change a ∈ S1.B.swarmRetainedBase S1.ρ x.1 ∪
      ⋃ j' : {j' : Fin (S1.C x.1).g // j' ≠ (s2bParBranchTorusIdx x).2.1},
        (S1.t x.1).torusMap j'.1 '' modelPuncturedTorus4D at ha
    rcases ha with hRet | hTor
    · exact Or.inl hRet
    · obtain ⟨j',hj'⟩ := mem_iUnion.mp hTor
      exact Or.inr (mem_iUnion.mpr ⟨j'.1, hj'⟩)
  have hBdy_Z : Disjoint (Set.range (extra05E_sub25_parBdry x).map) (Z x) := by
    rw [Set.disjoint_left]
    rintro pt hB (((hU | (hExt | hDual)) | hCr) | (hRet | hTor))
    · exact Set.disjoint_left.mp hExtraBdy hB hU
    · exact Set.disjoint_left.mp (hBdyExt x) hB hExt
    · rcases mem_iUnion.mp hDual with ⟨m, hm⟩
      exact Set.disjoint_left.mp (sep.hM1_clear_stage1Tor m x.1 (s2bParBranchTorusIdx x).2.1) (hBdy_tor x hB) hm
    · exact Set.disjoint_left.mp (s2b_stage1ParTorus_clear_crescent Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint
        (Z_extra := outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv)
        subset_union_right hClear (s2bParBranchTorusIdx x).2.2) (hBdy_tor x hB) hCr
    · exact Set.disjoint_left.mp (hBdy_disj_ret x) hB hRet
    · rcases mem_iUnion.mp hTor with ⟨j', hj'⟩
      exact Set.disjoint_left.mp ((S1.t x.1).htor_pw j'.2.symm) (hBdy_tor x hB) hj'
  have hCore_Z : Disjoint (Set.range (G.C x).disc.core) (Z x) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ hZ
    rcases hZ with (((hU | hCore) | hCr) | hR)
    · exact Set.disjoint_left.mp hExtraCore ⟨u, rfl⟩ hU
    · exact Set.disjoint_left.mp (G.core_disj x) ⟨u, rfl⟩ hCore
    · by_cases hopen : (u : Euc 2) ∈ OpenD2
      · exact G.open_disj x u hopen (Or.inr hCr)
      · have hn1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2)
            (le_of_not_gt fun h => hopen (mem_ball_zero_iff.mpr h))
        let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hn1⟩
        exact Set.disjoint_left.mp (hBdy_Z) ⟨q, ((G.C x).disc.agrees_boundary q).symm⟩ (Or.inl (Or.inr hCr))
    · by_cases hopen : (u : Euc 2) ∈ OpenD2
      · exact G.open_disj x u hopen (Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1, hR_sub x hR⟩)))
      · have hn1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2)
            (le_of_not_gt fun h => hopen (mem_ball_zero_iff.mpr h))
        let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hn1⟩
        exact Set.disjoint_left.mp (hBdy_Z) ⟨q, ((G.C x).disc.agrees_boundary q).symm⟩ (Or.inr hR)
  obtain ⟨rZ, ρZ, hrZ, hrZ1, hρZ, hρZ1, hThinZ⟩ :=
    s2b_exists_thinNormal_disj_closed (G.C x) isClosed_univ (hZ_cl x)
      (by rw [Set.image_univ]; exact hCore_Z) (hBdy_Z)
  have hCore_inj : Set.InjOn (G.C x).disc.core Set.univ := by
    intro u _ v _ heq
    by_contra hne
    exact Sel.self_inj_off_P x u v (hnotP u) (hnotP v) hne heq
  obtain ⟨ri, ρi, hri, hri1, hρi, hρi1, hInj⟩ :=
    (G.C x).exists_thinNormal_injOn_punctured_v5 isClosed_univ hCore_inj
  obtain ⟨ro, ρo, hro, hro1, hρo, hρo1, hO⟩ := hOpen x
  let r0 := max (max rZ ri) ro
  let ρ0 := min (min ρZ ρi) ρo
  have hr0 : 0 < r0 := hri.trans_le ((le_max_right _ _).trans (le_max_left _ _))
  have hr1 : r0 < 1 := max_lt (max_lt hrZ1 hri1) hro1
  have hρ0 : 0 < ρ0 := lt_min (lt_min hρZ hρi) hρo
  have hρ1 : ρ0 ≤ 1 := (min_le_right _ _).trans hρo1
  let C := (G.C x).thinNormal hρ0 hρ1 hr0 hr1
  have hDZ : Disjoint (Set.range C.disc.framing) (Z x) := by
    simpa only [C, Set.mem_univ, Set.ofPred_true, Set.image_univ] using
      hThinZ hρ0 hρ1 hr0 hr1 ((le_max_left _ _).trans (le_max_left _ _))
        ((min_le_left _ _).trans (min_le_left _ _))
  have hDi := hInj hρ0 hρ1 hr0 hr1 ((le_max_right _ _).trans (le_max_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _))
  have hInjC : Function.Injective C.disc.framing := by
    intro p q heq
    apply isEmbedding_handleToEuc4.injective
    apply hDi ⟨p, mem_univ _, rfl⟩ ⟨q, mem_univ _, rfl⟩
    rw [C.disc.extMap_eq, C.disc.extMap_eq]; exact heq
  have hDO := hO hρ0 hρ1 hr0 hr1 (le_max_right _ _) (min_le_right _ _)
  have hDext : Disjoint (Set.range C.disc.framing) (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) := hDZ.mono_right (fun _ h => Or.inl (Or.inl (Or.inr (Or.inl h))))
  have hDexact (m : Qv.Q.S.κ) : Disjoint (Set.range C.disc.framing) (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
    hDZ.mono_right (fun _ h => Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨m, Or.inr h⟩)))))
  refine ⟨{
    C := C
    hInj := hInjC
    hSub_G := (G.C x).thinNormal_range_subset hρ0 hρ1 hr0 hr1,
    hOpen_lower := ?_,
    hOpen_obs := ?_,
    hRange_clear_exact := hDexact,
    hRange_clear_MA1 := fun m => hDZ.mono_right (fun _ h => Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨m, Or.inl h⟩))))),
    hRange_clear_crescent := fun m => hDZ.mono_right (fun _ h => Or.inl (Or.inr (mem_iUnion.mpr ⟨m, h⟩))),
    hRange_clear_ext := hDext }, ?_, ?_, ?_⟩
  · rw [S1.stage1_thickening_eq x.1]
    refine Disjoint.union_right (hDZ.mono (Set.image_subset_range _ _) (fun _ h => Or.inr (Or.inl h))) ?_
    refine disjoint_iUnion_right.mpr fun j' => ?_
    by_cases hj : j' = (s2bParBranchTorusIdx x).2.1
    · subst j'; exact hDO.mono_right subset_union_right
    · exact hDZ.mono (Set.image_subset_range _ _) (fun _ h => Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j', hj⟩, h⟩)))
  · rw [Set.disjoint_left]
    rintro a ha (((hK | hCol) | hBdy) | hNS)
    · exact Set.disjoint_left.mp C.disc.disjoint_K (Set.image_subset_range _ _ ha) hK
    · rcases mem_iUnion.mp hCol with ⟨k, hk⟩
      by_cases h : x.1 = k
      · subst k
        exact Set.disjoint_left.mp hDext (Set.image_subset_range _ _ ha) (SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 _ hk)
      · exact Set.disjoint_left.mp hDext (Set.image_subset_range _ _ ha)
          (SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 h (Set.image_subset_range _ _ hk))
    · exact Set.disjoint_left.mp hDO ha (Or.inl hBdy)
    · rcases mem_iUnion.mp hNS with ⟨m, hm⟩
      have hh : SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) := by
        rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)]
        exact subset_union_left
      exact Set.disjoint_left.mp (hDexact m) (Set.image_subset_range _ _ ha) (hh hm)
  · exact hDZ.mono_right (fun _ h => Or.inl (Or.inl (Or.inl h)))
  · exact (G.C x).thinNormal_core_eq hρ0 hρ1 hr0 hr1
  · exact hDO.mono_right subset_union_left

/-- The corresponding literal height-one branch, with its V3B path
certificate, all child hypotheses, small body, and avoidance of the
dynamic obstacle. No data for other selected branches is needed. -/
theorem cdxSolUltra_emptyBranch_v3b_avoiding_closed
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hExt : V0Stage1ExtClear S1)
    (Sel : Extra05EPunctureSelection G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hEmpty : Sel.P x = ∅)
    (Zextra : Set M) (hZextra : IsClosed Zextra)
    (hExtraCore : Disjoint (Set.range (G.C x).disc.core) Zextra)
    (hExtraBdy : Disjoint (Set.range (extra05E_sub25_parBdry x).map) Zextra) :
    ∃ H : SmoothModelGrope4D (extra05E_sub25_parBdry x) 1,
      CdxAstraV3BStagePaths H.stage (v6StepDKbB Qv) ∧
      H.bodyCarrier ∩ (S1.T x.1).stage.toThickened.thickening = Set.range (extra05E_sub25_parBdry x).map ∧
      Disjoint (H.bodyCarrier ∪ H.openCapsCarrier) Zextra ∧
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) (H.bodyCarrier ∪ H.openCapsCarrier) ∧
      (∀ i, (H.childA i).disc.doublePoints.Finite) ∧
      (∀ i, (H.childB i).disc.doublePoints.Finite) ∧
      (∀ i, CdxUltra25TopCapGood (sep := sep) (H.childA i)) ∧
      (∀ i, CdxUltra25TopCapGood (sep := sep) (H.childB i)) := by
  obtain ⟨E,hEZ,_,hEOpen⟩ := cdxSolUltra_emptyBranch_embedded_avoiding_closed
    hFull probe hClear hExt Sel x hEmpty Zextra hZextra hExtraCore hExtraBdy
  have hSub : Set.range (extra05E_sub25_parBdry x).map ⊆ (S1.T x.1).stage.toThickened.thickening := by
    rcases x with ⟨k,⟨j | j,h⟩⟩
    · exact (S1.T k).stage.toThickened.basisA_subset j
    · exact (S1.T k).stage.toThickened.basisB_subset j
  have hWall : v6StepDKbB Qv ⊆ v0AllCapBdy Qv :=
    fun _ h => by
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp h
      exact Set.mem_iUnion.mpr ⟨k,Or.inr hk⟩
  have hOpenB : Disjoint (Set.range E.C.disc.framing \ Set.range (extra05E_sub25_parBdry x).map)
      (v6StepDKbB Qv) := by
    apply (hEOpen.mono_right hWall).mono_left
    rintro _ ⟨⟨p,rfl⟩,hp⟩
    refine ⟨p,?_,rfl⟩
    apply mem_ball_zero_iff.mpr
    by_contra! hn
    have he : ‖(p.1 : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) hn
    let q : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr he⟩
    exact hp ⟨q,(E.C.disc.agrees_boundary q).symm⟩
  have hW : HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range E.C.disc.framing) :=
    (cdx25B_generic_small G x).mono E.hSub_G
  have hCap : HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range E.C.disc.framing) :=
    hasControlDiameter_mono_radius (fun t => by
      rw [extra05E_r1Whit_eq_twelfth_r1Cap η_fill t]
      linarith [(extra05_r1CapRadius η_fill).pos t]) hW
  have hBody : HasControlDiameter r (extra05E_r1BodyRadius η_fill) (Set.range E.C.disc.framing) :=
    hasControlDiameter_mono_radius (fun t => by
      rw [extra05E_r1Whit_eq_twoThirds_chain3_body η_fill t]
      have hch : chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega) t ≤
          extra05E_r1BodyRadius η_fill t := chainControlRadius_le_self _ (by omega) t
      have hpos := (chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega)).pos t
      linarith) hW
  have hInt : Disjoint (E.C.disc.framing '' handleInterior) (v0AllCapBdy Qv) :=
    hEOpen.mono_left (Set.image_mono (by exact fun _ hp => hp.1))
  obtain ⟨H,hV,hB,hO,hSeam,hFA,hFB,hGA,hGB⟩ :=
    sub24_07C_embeddedGrope1_of_openClear (sep := sep) hSub E.C E.hInj E.hOpen_lower
      (R_out := 1/2) (by norm_num) hOpenB hCap hInt E.hRange_clear_exact
  have hBO : H.bodyCarrier ∪ H.openCapsCarrier ⊆ Set.range E.C.disc.framing :=
    union_subset hB (hO.trans (Set.image_subset_range _ _))
  exact ⟨H,swRootWire_stagePaths_of_sub24_07B (by norm_num) hV,hSeam,
    hEZ.mono_left hBO,hBody.mono hBO,hFA,hFB,hGA,hGB⟩

#print axioms cdxSolUltra_emptyBranch_embedded_avoiding_closed
#print axioms cdxSolUltra_emptyBranch_v3b_avoiding_closed

end Poincare4DModern.Core
