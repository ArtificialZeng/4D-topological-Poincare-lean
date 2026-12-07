import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2C2_GlobalBodyFamily4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_11_TwoWallOpenBase4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_12_ParallelSeamClosedClear4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_02_PointwiseRound1Assembly4D

/-!
Global normal-thinning thresholds for **arbitrary closed kept bases off the
selected punctures**. The thinned framings of the kept bases avoid the two
entire cap walls in their open part, every Stage-1 external obstacle, the
exact dual core, the A-core, and the crescent. Pairwise disjoint open
neighborhoods separate all kept base images simultaneously. The shell
insertion, its gluing along puncture seams, and its top caps remain separate.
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
/-- Simultaneous literal kept-base thresholds in the original generic-cap
family. The global pairwise disjointness survives any independent further
admissible thinning in each branch. No thin replacement of either full
attaching region is used. -/
theorem cdxUltra25_thin_kept_base_family
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (Sel : Extra05EPunctureSelection G)
    (hExt : V0Stage1ExtClear S1)
    (Kdom : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Set ClosedD2)
    (hClosed : ∀ x, IsClosed (Kdom x))
    (hOffP : ∀ x u, u ∈ Kdom x → u ∉ Sel.P x) :
    ∃ U : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Set M,
      Pairwise (Disjoint on U) ∧
      ∀ x, IsOpen (U x) ∧
        ∃ (Rmin ρmax : ℝ), 0 < Rmin ∧ Rmin < 1 ∧ 0 < ρmax ∧ ρmax ≤ 1 ∧
          ∀ {ρ' r₀ : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1),
            Rmin ≤ r₀ → ρ' ≤ ρmax →
            let C := (G.C x).thinNormal hρ'0 hρ'1 hr0 hr1
            let B := C.disc.framing '' {p : StandardHandle | p.1 ∈ Kdom x}
            let O := C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ p.1 ∈ Kdom x}
            Set.range C.disc.framing ⊆ Set.range (G.C x).disc.framing ∧
            Set.InjOn C.disc.extMap (handleToEuc4 '' {p : StandardHandle | p.1 ∈ Kdom x}) ∧
            B ⊆ U x ∧
            Disjoint O (S1.T x.1).stage.toThickened.thickening ∧
            Disjoint O (v0Stage4Obs Qv) ∧
            (∀ m, Disjoint B (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
            (∀ m, Disjoint B (Set.range (sep.M_A1 m).disc.core)) ∧
            (∀ m, Disjoint B ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)) ∧
            Disjoint B (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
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
  let Keep (x : Idx) : Set M := (G.C x).disc.core '' Kdom x ∪ Set.range (extra05E_sub25_parBdry x).map
  have hKeep_cpt (x : Idx) : IsCompact (Keep x) :=
    ((hClosed x).isCompact.image (G.C x).disc.core.continuous).union (isCompact_range (extra05E_sub25_parBdry x).isEmbedding.continuous)
  have hKeep_ne (x : Idx) : (Keep x).Nonempty := ⟨_, Or.inr ⟨extra05E_baseAttPt, rfl⟩⟩
  have hKeep_lf : LocallyFinite Keep :=
    G.lf.subset fun x => union_subset ((Set.image_subset_range _ _).trans (G.C x).disc.range_core_subset)
      (by rintro _ ⟨q, rfl⟩; exact ⟨q.1, (G.C x).disc.agrees_boundary q⟩)
  have hCoreBdy (x y : Idx) (hne : x ≠ y) :
      Disjoint ((G.C x).disc.core '' Kdom x) (Set.range (extra05E_sub25_parBdry y).map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hB
    by_cases h1 : (u : Euc 2) ∈ OpenD2
    · exact G.open_disj x u h1 (Or.inl (Or.inl (mem_iUnion.mpr ⟨y.1, hBdy_T y hB⟩)))
    · have hn1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2)
          (le_of_not_gt fun h => h1 (mem_ball_zero_iff.mpr h))
      let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hn1⟩
      exact Set.disjoint_left.mp (s2b_parBdry_pw S1 (hG_eq := sep.hG_eq) hne)
        ⟨q, ((G.C x).disc.agrees_boundary q).symm⟩ hB
  have hKeep_pw : Pairwise (Disjoint on Keep) := by
    intro x y hne
    refine Disjoint.union_left (Disjoint.union_right ?_ (hCoreBdy x y hne))
      (Disjoint.union_right (hCoreBdy y x hne.symm).symm (s2b_parBdry_pw S1 (hG_eq := sep.hG_eq) hne))
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
    exact Sel.pair_disj_off_P x y hne u v (hOffP x u hu) (hOffP y v hv) heq.symm
  obtain ⟨U, hU_open, hU_sub, hU_pw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_locallyFinite_closed_Boost Keep hKeep_lf
      (fun x => (hKeep_cpt x).isClosed) hKeep_ne hKeep_pw
  let R (x : Idx) : Set M := S1.B.swarmRetainedBase S1.ρ x.1 ∪
    ⋃ j' : {j' : Fin (S1.C x.1).g // j' ≠ (s2bParBranchTorusIdx x).2.1},
      (S1.t x.1).torusMap j'.1 '' modelPuncturedTorus4D
  let Z (x : Idx) : Set M := (U x)ᶜ ∪ extra05E_sub25_Zcore sep x ∪ extra05E_crescentUnion Qv ∪ R x
  have hR_cl (x : Idx) : IsClosed (R x) :=
    (s2b_isCompact_swarmRetainedBase S1 x.1).isClosed.union (isClosed_iUnion_of_finite fun j' =>
      (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((S1.t x.1).htor_cd j'.1).continuousOn.mono ((S1.t x.1).htor_dom j'.1))).isClosed)
  have hZ_cl (x : Idx) : IsClosed (Z x) :=
    ((((hU_open x).isClosed_compl.union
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
  have hBdy_Z (x : Idx) : Disjoint (Set.range (extra05E_sub25_parBdry x).map) (Z x) := by
    rw [Set.disjoint_left]
    rintro pt hB (((hU | (hExt | hDual)) | hCr) | (hRet | hTor))
    · exact hU (hU_sub x (Or.inr hB))
    · exact Set.disjoint_left.mp (hBdyExt x) hB hExt
    · rcases mem_iUnion.mp hDual with ⟨m, hm⟩
      exact Set.disjoint_left.mp (sep.hM1_clear_stage1Tor m x.1 (s2bParBranchTorusIdx x).2.1) (hBdy_tor x hB) hm
    · exact Set.disjoint_left.mp (s2b_stage1ParTorus_clear_crescent Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint
        (Z_extra := outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv)
        subset_union_right hClear (s2bParBranchTorusIdx x).2.2) (hBdy_tor x hB) hCr
    · exact Set.disjoint_left.mp (hBdy_disj_ret x) hB hRet
    · rcases mem_iUnion.mp hTor with ⟨j', hj'⟩
      exact Set.disjoint_left.mp ((S1.t x.1).htor_pw j'.2.symm) (hBdy_tor x hB) hj'
  have hCore_Z (x : Idx) : Disjoint ((G.C x).disc.core '' Kdom x) (Z x) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hZ
    rcases hZ with (((hU | hCore) | hCr) | hR)
    · exact hU (hU_sub x (Or.inl ⟨u, hu, rfl⟩))
    · exact Set.disjoint_left.mp (G.core_disj x) ⟨u, rfl⟩ hCore
    · by_cases hopen : (u : Euc 2) ∈ OpenD2
      · exact G.open_disj x u hopen (Or.inr hCr)
      · have hn1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2)
            (le_of_not_gt fun h => hopen (mem_ball_zero_iff.mpr h))
        let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hn1⟩
        exact Set.disjoint_left.mp (hBdy_Z x) ⟨q, ((G.C x).disc.agrees_boundary q).symm⟩ (Or.inl (Or.inr hCr))
    · by_cases hopen : (u : Euc 2) ∈ OpenD2
      · exact G.open_disj x u hopen (Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1, hR_sub x hR⟩)))
      · have hn1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2)
            (le_of_not_gt fun h => hopen (mem_ball_zero_iff.mpr h))
        let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hn1⟩
        exact Set.disjoint_left.mp (hBdy_Z x) ⟨q, ((G.C x).disc.agrees_boundary q).symm⟩ (Or.inr hR)
  refine ⟨U, hU_pw, fun x => ⟨hU_open x, ?_⟩⟩
  obtain ⟨rZ, ρZ, hrZ, hrZ1, hρZ, hρZ1, hThinZ⟩ :=
    s2b_exists_thinNormal_disj_closed (G.C x) (hClosed x) (hZ_cl x) (hCore_Z x) (hBdy_Z x)
  have hCore_inj : Set.InjOn (G.C x).disc.core (Kdom x) := by
    intro u hu v hv heq
    by_contra hne
    exact Sel.self_inj_off_P x u v (hOffP x u hu) (hOffP x v hv) hne heq
  obtain ⟨ri, ρi, hri, hri1, hρi, hρi1, hInj⟩ :=
    (G.C x).exists_thinNormal_injOn_punctured_v5 (hClosed x) hCore_inj
  obtain ⟨ro, ρo, hro, hro1, hρo, hρo1, hO⟩ := hOpen x
  let Rmin := max (max rZ ri) ro
  let ρmax := min (min ρZ ρi) ρo
  refine ⟨Rmin, ρmax, hri.trans_le ((le_max_right _ _).trans (le_max_left _ _)),
    max_lt (max_lt hrZ1 hri1) hro1, lt_min (lt_min hρZ hρi) hρo,
    (min_le_right _ _).trans hρo1, ?_⟩
  intro ρ' r₀ hρ0 hρ1 hr0 hr1 hrGe hρLe C B O
  have hDZ : Disjoint B (Z x) :=
    hThinZ hρ0 hρ1 hr0 hr1 (((le_max_left _ _).trans (le_max_left _ _)).trans hrGe)
      (hρLe.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hDi := hInj hρ0 hρ1 hr0 hr1 (((le_max_right _ _).trans (le_max_left _ _)).trans hrGe)
    (hρLe.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hDO := hO hρ0 hρ1 hr0 hr1 ((le_max_right _ _).trans hrGe) (hρLe.trans (min_le_right _ _))
  have hO_sub : O ⊆ C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} :=
    Set.image_mono (fun _ h => h.1)
  have hOB : O ⊆ B := Set.image_mono (fun _ h => h.2)
  have hDext : Disjoint B (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) :=
    hDZ.mono_right (fun _ h => Or.inl (Or.inl (Or.inr (Or.inl h))))
  have hDexact (m : Qv.Q.S.κ) : Disjoint B (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
    hDZ.mono_right (fun _ h => Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨m, Or.inr h⟩)))))
  have hB_U : B ⊆ U x := by
    intro a ha
    by_contra hn
    exact Set.disjoint_left.mp hDZ ha (Or.inl (Or.inl (Or.inl hn)))
  refine ⟨(G.C x).thinNormal_range_subset hρ0 hρ1 hr0 hr1, hDi, hB_U, ?_, ?_, hDexact,
    fun m => hDZ.mono_right (fun _ h => Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨m, Or.inl h⟩))))),
    fun m => hDZ.mono_right (fun _ h => Or.inl (Or.inr (mem_iUnion.mpr ⟨m, h⟩))), hDext⟩
  · rw [S1.stage1_thickening_eq x.1]
    refine Disjoint.union_right (hDZ.mono hOB (fun _ h => Or.inr (Or.inl h))) ?_
    refine disjoint_iUnion_right.mpr fun j' => ?_
    by_cases hj : j' = (s2bParBranchTorusIdx x).2.1
    · subst j'; exact hDO.mono hO_sub subset_union_right
    · exact hDZ.mono hOB (fun _ h => Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j', hj⟩, h⟩)))
  · rw [Set.disjoint_left]
    rintro a ha (((hK | hCol) | hBdy) | hNS)
    · exact Set.disjoint_left.mp C.disc.disjoint_K (Set.image_subset_range _ _ ha) hK
    · rcases mem_iUnion.mp hCol with ⟨k, hk⟩
      by_cases h : x.1 = k
      · subst k
        exact Set.disjoint_left.mp hDext (hOB ha) (SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 _ hk)
      · exact Set.disjoint_left.mp hDext (hOB ha)
          (SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 h (Set.image_subset_range _ _ hk))
    · exact Set.disjoint_left.mp hDO (hO_sub ha) (Or.inl hBdy)
    · rcases mem_iUnion.mp hNS with ⟨m, hm⟩
      have hh : SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) := by
        rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)]
        exact subset_union_left
      exact Set.disjoint_left.mp (hDexact m) (hOB ha) (hh hm)

#print axioms cdxUltra25_thin_kept_base_family

end Poincare4DModern.Core
