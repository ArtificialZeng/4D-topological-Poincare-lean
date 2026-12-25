import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_50_WideDirectChildAssembly4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Allow a normal-fiber orientation correction at the sphere-side seam
while keeping the true selected bB outer frame and all transverse signs. -/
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



set_option maxHeartbeats 2400000 in
theorem cdx25B2_wide_coreEntry_of_flipped_annulus
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k)
    (flipW : Bool)
    (A : Cdx25BWideAnnulusData B x j (s31c_smoothCap_flipNormal Sph.D_sph flipW)) :
    CdxUltra25WideCoreEntryCap B x ((B.branch x).bB j) := by
  let D_in := s31c_smoothCap_flipNormal Sph.D_sph flipW
  have hCore : D_in.disc.core = Sph.D_sph.disc.core := s31c_smoothCap_flipNormal_core_eq _ _
  have hMap : discCoreMap4D D_in.disc = discCoreMap4D Sph.D_sph.disc :=
    s31c_smoothCap_flipNormal_discCoreMap4D_eq _ _
  have hRange_eq : Set.range D_in.disc.framing = Set.range Sph.D_sph.disc.framing :=
    s31c_smoothCap_flipNormal_range_eq _ _
  have hFin_in : D_in.disc.doublePoints.Finite := by
    rw [s31c_smoothCap_flipNormal_doublePoints_eq]
    exact Sph.hFin
  have hSeamBody := cdx25B_wide_seam_in_body B x j
  have hSphClear : Disjoint (Set.range D_in.disc.framing) (cdxUltra25_directChildCarrierObs B x) := by
    rw [hRange_eq]
    exact cdx25B_wide_sphere_clear_carriers B x Sph.toS31CSub25PuncturedDualSphere
  have hAnnExact (m : Qv.Q.S.κ) :
      Disjoint (A.F '' cdx25B_annulus ∪ A.V)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ Set.range (sep.M_B1 m).disc.core) := by
    apply A.hAnn_exact.mono_right
    apply subset_trans _ (Set.subset_iUnion (fun m => SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) m)
    exact union_subset (extra05_neckSlab_sub_exactDualCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)) subset_union_right
  obtain ⟨D,hFin,hRange,hOpen,hHalf,hGerm,hOuter⟩ :=
    s31c_attachSmoothAnnulus4D_finDP D_in hFin_in
      (s31c_smoothCap_flipNormal_collar_inj _ _ Sph.hCollar_inj) (by
        rw [hCore]
        exact Sph.hCore_half_disj)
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
    · exact not_lt_of_ge hw (Sph.hHit_inner m w v (by rw [← hCore]; exact hwe.trans he)).1
    · exact Set.disjoint_left.mp (hAnnExact m) (Or.inl hAnn) (Or.inr ⟨v,he.symm⟩)
    · exact Set.disjoint_left.mp (hAnnExact m) (Or.inr hV) (Or.inr ⟨v,he.symm⟩)
  have hPairAll (m : Qv.Q.S.κ) := s31c_transport_filledPairing_scale32 P.orient
    Sph.D_sph D (sep.M_B1 m) (by simpa only [hCore] using hHalf)
      (by simpa only [hMap] using hGerm) (Sph.hHit_inner m) (hHitHalf m) (Sph.hHit_transv m)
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
    · rw [hHalf u hu,hCore] at hz
      exact Set.disjoint_left.mp (Sph.hCore_clear_neckSlab m) ⟨_,rfl⟩ hz
    · rcases hOuter u (le_of_not_ge hu) with (⟨w,_,he⟩ | hAnn) | hV
      · rw [hCore] at he
        exact Set.disjoint_left.mp (Sph.hCore_clear_neckSlab m) ⟨w,he⟩ hz
      · exact Set.disjoint_left.mp (hAnnExact m) (Or.inl hAnn) (Or.inl hz)
      · exact Set.disjoint_left.mp (hAnnExact m) (Or.inr hV) (Or.inl hz)
  have hMerS : (A.merTube ∩ Set.range Sph.D_sph.disc.framing).Nonempty := by
    let q : attachingRegion := extra05E_baseAttPt
    let b_in := s31cFramedDiskBoundaryFlip Sph.b_punc flipW
    refine ⟨b_in.map q,A.hAnn_mer (Or.inr (A.hV_seam ⟨q,rfl⟩)),?_⟩
    rw [← hRange_eq]
    exact ⟨q.1,D_in.disc.agrees_boundary q⟩
  have hChildSub : Set.range D.disc.framing ⊆ A.merTube ∪ Set.range Sph.D_sph.disc.framing := by
    intro y hy
    rcases hRange hy with (hS|hA)|hV
    · exact Or.inr (hRange_eq ▸ hS)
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
    rw [hHalf u hu.le,hCore] at hm
    exact Set.disjoint_left.mp (Sph.hCore_clear_capBdy m) ⟨_,rfl⟩ hm
  refine ⟨D,hFin,⟨hSize,hInner,hClearNeck,fun m => (hPairAll m).1,
    fun m => (hPairAll m).2.1,fun m => (hPairAll m).2.2⟩,
    hOpenClear.mono_left ?_,1/2,by norm_num,by norm_num,hOpenClear.mono_left ?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨(u,⟨0,mem_closedBall_self zero_le_one⟩),hu,rfl⟩
  · exact image_mono (by exact fun _ h => h.2)

end Pointwise
#print axioms cdx25B2_wide_coreEntry_of_flipped_annulus
end Poincare4DModern.Core
