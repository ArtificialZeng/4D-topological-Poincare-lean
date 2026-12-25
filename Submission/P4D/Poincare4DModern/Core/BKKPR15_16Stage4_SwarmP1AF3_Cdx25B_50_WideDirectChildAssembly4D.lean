import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_49_WideRegularExit4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Direct wide ChildB cap assembly on the actual B seam. The direct V3
package only needs the top-cap diameter: allow the meridian corridor
one eighth of the cap radius, rather than requiring all its pieces in
one native Stage-1 room. The signed pairings and double points are
transported by the existing relative smooth-annulus theorem. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Pointwise
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}



abbrev cdx25B_directMerRadius (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (extra05_r1CapRadius η_fill) 2 (by omega)

lemma cdx25B_directMerRadius_eq (η_fill : ControlRadius) (t : HalfLine) :
    cdx25B_directMerRadius η_fill t = (1/8 : ℝ) * extra05_r1CapRadius η_fill t := by
  unfold cdx25B_directMerRadius
  rw [chainControlRadius_eq_div_of_one_lipschitz _ (extra05E_r1CapRadius_one_lipschitz η_fill)]
  norm_num; ring

abbrev Cdx25BWideAnnulusData
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    {b_in : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (D_in : SmoothCap4D b_in) :=
  Cdx25BAnnulusGeometry D_in ((B.branch x).bB j)
    (cdxUltra25_directChildCarrierObs B x)
    (⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
    r (cdx25B_directMerRadius η_fill)

theorem cdx25B_wide_seam_in_body
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g) :
    Set.range ((B.branch x).bB j).map ⊆ cdxUltra25_directChildCarrierObs B x := by
  intro y hy
  have hB : y ∈ (B.branch x).bodyEnv := by
    obtain ⟨q,rfl⟩ := hy
    rw [(B.branch x).hBody_eq,(B.branch x).hbB_eq j q]
    exact Or.inr (mem_iUnion.mpr ⟨j,_,s2bCollarOutPt_mem_model true q,rfl⟩)
  exact Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨x,hB⟩))))

theorem cdx25B_wide_sphere_clear_carriers
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphere Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k) :
    Disjoint (Set.range Sph.D_sph.disc.framing) (cdxUltra25_directChildCarrierObs B x) := by
  unfold cdxUltra25_directChildCarrierObs
  refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
    Sph.hFraming_disj_body (disjoint_iUnion_right.mpr Sph.hFraming_disj_stage1)) ?_)
    ((Sph.hFraming_disj_collar x.1).mono_right (Set.image_subset_range _ _))) ?_
  · rw [Set.disjoint_left]
    intro y hy hz
    obtain ⟨⟨l,j⟩,hj⟩ := mem_iUnion.mp hz
    cases hk : S1.kind l j with
    | parallelTorus => simp [hk] at hj
    | localFill _ fill _ _ _ _ _ _ =>
      simp only [hk] at hj
      have hn : ¬ S1.isParTorus l j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hk]
      obtain ⟨_,⟨p,hp,rfl⟩,he⟩ := (union_subset fill.hGA_sub fill.hGB_sub) hj
      exact Set.disjoint_left.mp (Sph.hFraming_disj_localFill l j hn) hy ⟨_,⟨p,hp.1.le,rfl⟩,he⟩
  · exact disjoint_iUnion_right.mpr fun (l : {l : Qv.Q.S.κ // l ≠ x.1}) => Sph.hFraming_disj_collar l.1

omit [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M] in
lemma cdx25B_direct_cap_size
    {Tube Sdual Cball MB Child : Set M}
    (hTube : HasControlDiameter r (cdx25B_directMerRadius η_fill) Tube)
    (hC : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) Cball)
    (hMB : HasControlDiameter r (extra05_r1WhitRadius η_fill) MB)
    (hCM : (Cball ∩ MB).Nonempty)
    (hS : Sdual ⊆ Cball ∪ MB)
    (hTS : (Tube ∩ Sdual).Nonempty)
    (hChild : Child ⊆ Tube ∪ Sdual) :
    HasControlDiameter r (extra05_r1CapRadius η_fill) Child := by
  have hCap := extra05E_r1CapRadius_one_lipschitz η_fill
  have hEta : ∀ t, stage4TwoRoundEta_v4 η_fill t ≤ (1/12000 : ℝ) * extra05_r1CapRadius η_fill t := by
    intro t
    have h := extra05E_twoRoundEta_le_thousandth_r1Whit η_fill t
    rw [extra05E_r1Whit_eq_twelfth_r1Cap η_fill t] at h
    linarith
  have hSsmall : HasControlDiameter r (cdx25B_directMerRadius η_fill) Sdual := by
    apply (extra05E_hasControlDiameter_union_weighted
      (R := cdx25B_directMerRadius η_fill) (chainControlRadius_one_lipschitz _ (by omega))
      (c₁ := 1/1000) (c₂ := 2/3) (by norm_num) (by norm_num)
      (fun t => by rw [cdx25B_directMerRadius_eq]; linarith [hEta t,(extra05_r1CapRadius η_fill).pos t])
      (fun t => by rw [cdx25B_directMerRadius_eq,extra05E_r1Whit_eq_twelfth_r1Cap]; ring_nf; rfl)
      (by norm_num) hC hMB hCM).mono hS
  exact (extra05E_hasControlDiameter_union_weighted hCap (c₁ := 1/8) (c₂ := 1/8)
    (by norm_num) (by norm_num)
    (fun t => le_of_eq (cdx25B_directMerRadius_eq η_fill t))
    (fun t => le_of_eq (cdx25B_directMerRadius_eq η_fill t))
    (by norm_num) hTube hSsmall hTS).mono hChild

set_option maxHeartbeats 2400000 in
theorem cdx25B_wide_coreEntry_of_annulus
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k)
    (A : Cdx25BWideAnnulusData B x j Sph.D_sph) :
    CdxUltra25WideCoreEntryCap B x ((B.branch x).bB j) := by
  have hSeamBody := cdx25B_wide_seam_in_body B x j
  have hSphClear := cdx25B_wide_sphere_clear_carriers B x Sph.toS31CSub25PuncturedDualSphere
  have hAnnExact (m : Qv.Q.S.κ) :
      Disjoint (A.F '' cdx25B_annulus ∪ A.V)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ Set.range (sep.M_B1 m).disc.core) := by
    apply A.hAnn_exact.mono_right
    apply subset_trans _ (Set.subset_iUnion (fun m => SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) m)
    exact union_subset (extra05_neckSlab_sub_exactDualCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)) subset_union_right
  obtain ⟨D,hFin,hRange,hOpen,hHalf,hGerm,hOuter⟩ :=
    s31c_attachSmoothAnnulus4D_finDP Sph.D_sph Sph.hFin Sph.hCollar_inj Sph.hCore_half_disj
      A.hU_open A.hAnn_sub A.hF_cd A.hF_bij A.hF_inj A.hIn A.hOut
      A.hDisj_sphere (A.hAnn_K.mono_left subset_union_left)
      ((hSphClear).mono (Set.image_subset_range _ _) hSeamBody)
      (A.hOpen_clear.mono subset_union_left hSeamBody)
      A.V A.hV_open A.hV_seam (A.hAnn_K.mono_left subset_union_right)
      (A.hOpen_clear.mono subset_union_right hSeamBody)
  have hHitHalf (m : Qv.Q.S.κ) (u v : ClosedD2)
      (he : D.disc.core u = (sep.M_B1 m).disc.core v) : ‖(u : Euc 2)‖ < 1/2 := by
    by_contra h
    rcases hOuter u (le_of_not_gt h) with (⟨w,hw,hwe⟩ | hAnn) | hV
    · exact not_lt_of_ge hw (Sph.hHit_inner m w v (hwe.trans he)).1
    · exact Set.disjoint_left.mp (hAnnExact m) (Or.inl hAnn) (Or.inr ⟨v,he.symm⟩)
    · exact Set.disjoint_left.mp (hAnnExact m) (Or.inr hV) (Or.inr ⟨v,he.symm⟩)
  have hPairAll (m : Qv.Q.S.κ) := s31c_transport_filledPairing_scale32 P.orient
    Sph.D_sph D (sep.M_B1 m) hHalf hGerm (Sph.hHit_inner m) (hHitHalf m) (Sph.hHit_transv m)
    (Classical.choice (Sph.hPair m))
  have hOpenClear : Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (cdxUltra25_directChildCarrierObs B x) := by
    apply (Disjoint.union_left (Disjoint.union_left
      (hSphClear.mono_left (Set.image_subset_range _ _))
      (A.hOpen_clear.mono_left subset_union_left)) (A.hOpen_clear.mono_left subset_union_right)).mono_left hOpen
  have hClearNeck (m : Qv.Q.S.κ) :
      Disjoint (Set.range D.disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u,rfl⟩ hz
    by_cases hu : ‖(u : Euc 2)‖ ≤ 1/2
    · rw [hHalf u hu] at hz
      exact Set.disjoint_left.mp (Sph.hCore_clear_neckSlab m) ⟨_,rfl⟩ hz
    · rcases hOuter u (le_of_not_ge hu) with (⟨w,_,he⟩ | hAnn) | hV
      · exact Set.disjoint_left.mp (Sph.hCore_clear_neckSlab m) ⟨w,he⟩ hz
      · exact Set.disjoint_left.mp (hAnnExact m) (Or.inl hAnn) (Or.inl hz)
      · exact Set.disjoint_left.mp (hAnnExact m) (Or.inr hV) (Or.inl hz)
  have hMerS : (A.merTube ∩ Set.range Sph.D_sph.disc.framing).Nonempty := by
    let q : attachingRegion := extra05E_baseAttPt
    refine ⟨Sph.b_punc.map q,A.hAnn_mer (Or.inr (A.hV_seam ⟨q,rfl⟩)),?_⟩
    exact ⟨q.1,Sph.D_sph.disc.agrees_boundary q⟩
  have hChildSub : Set.range D.disc.framing ⊆ A.merTube ∪ Set.range Sph.D_sph.disc.framing := by
    intro y hy
    rcases hRange hy with (hS|hA)|hV
    · exact Or.inr hS
    · exact Or.inl (A.hAnn_mer (Or.inl hA))
    · exact Or.inl (A.hAnn_mer (Or.inr hV))
  obtain ⟨hCSmall,hCM⟩ := s31c_sub25_cball_props Qv sep k
  have hSize := cdx25B_direct_cap_size (η_fill := η_fill) A.hMer_small hCSmall
    (sep.validMB1.hSmall k) hCM Sph.hFraming_sub hMerS hChildSub
  have hInner (m : Qv.Q.S.κ) : Disjoint
      (D.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1/2})
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u,hu,rfl⟩ hm
    rw [hHalf u hu.le] at hm
    exact Set.disjoint_left.mp (Sph.hCore_clear_capBdy m) ⟨_,rfl⟩ hm
  refine ⟨D,hFin,⟨hSize,hInner,hClearNeck,fun m => (hPairAll m).1,
    fun m => (hPairAll m).2.1,fun m => (hPairAll m).2.2⟩,
    hOpenClear.mono_left ?_,1/2,by norm_num,by norm_num,hOpenClear.mono_left ?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨(u,⟨0,mem_closedBall_self zero_le_one⟩),hu,rfl⟩
  · exact image_mono (by exact fun _ h => h.2)

end Pointwise
#print axioms cdx25B_directMerRadius_eq
#print axioms cdx25B_wide_seam_in_body
#print axioms cdx25B_wide_sphere_clear_carriers
#print axioms cdx25B_direct_cap_size
#print axioms cdx25B_wide_coreEntry_of_annulus
end Poincare4DModern.Core
