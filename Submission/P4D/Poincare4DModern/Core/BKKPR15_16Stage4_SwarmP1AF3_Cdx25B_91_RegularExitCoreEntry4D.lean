import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_83_PointwiseThreePieceCoreEntry4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_37_FlippedCoreEntry4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_07_SphereV2Refinement4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Final direct cap assembly with the actual shell-side annulus,
including a relatively narrowed inner frame and either normal
orientation at the sphere. No literal unthinned exit model is
required. Every carrier and exact-core clearance is preserved. -/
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




theorem cdx25B_wide_coreEntry_of_regular_exit
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k)
    (flipW : Bool) (A E : Cdx25B2RegularAnnulus M)
    (hAIn : ∀ q : attachingRegion, A.F (handleToEuc4 q.1) =
      (s31cFramedDiskBoundaryFlip Sph.b_punc flipW).map q)
    (hMatch : ∀ q : attachingRegion,
      A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) = E.F (handleToEuc4 q.1))
    (hOut : ∀ q : attachingRegion, E.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) = ((B.branch x).bB j).map q)
    (hSep : Disjoint (A.F '' cdx25B_openAnnulus) (E.F '' cdx25B_annulus))
    (hACar : Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs B x))
    (hOpen : Disjoint (E.F '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs B x))
    (hAExact : Disjoint (A.F '' cdx25B_annulus) (stage3WhitneyObstacle P Qv.Q.S.F' ∪
      ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (hExact : Disjoint (E.F '' cdx25B_annulus) (stage3WhitneyObstacle P Qv.Q.S.F' ∪
      ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (hASphere : Disjoint (A.F '' cdx25B_annulus)
      (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
    (hSphere : Disjoint (E.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing))
    (hASmall : HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A.F '' cdx25B_annulus))
    (hSmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (E.F '' cdx25B_annulus)) :
    CdxUltra25WideCoreEntryCap B x ((B.branch x).bB j) := by
  obtain ⟨Room,hRoom,hRoomSub,hRoomSmall⟩ :=
    cdx25B_joined_meridian_room η_fill P.continuous_r A E hASmall hSmall hMatch
  let Zcar := cdxUltra25_directChildCarrierObs B x
  let Zexact := ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)
  let Kobs := stage3WhitneyObstacle P Qv.Q.S.F'
  let Srange := Set.range Sph.D_sph.disc.framing
  let Z := Zcar ∪ (Kobs ∪ Zexact)
  have hZexact : IsClosed Zexact := by
    dsimp only [Zexact]
    simp_rw [cdx25B2_exactDualCore_eq (sep := sep)]
    rw [Set.iUnion_union_distrib]
    exact (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1.union
      (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)
  have hZ : IsClosed Z :=
    (cdxUltra25_directChildCarrierObs_isClosed B x).union (Qv.Q.S.isClosed_obstacleW.union hZexact)
  have hSrange : IsClosed Srange := (isCompact_range Sph.D_sph.disc.framing.continuous).isClosed
  let V_join := Room ∩ (Z ∪ Srange)ᶜ
  have hVjoin : IsOpen V_join := hRoom.inter (hZ.union hSrange).isOpen_compl
  have hAnn (q : attachingRegion) : handleToEuc4 q.1 ∈ cdx25B_annulus := by
    simpa [handleToEuc4] using cdx25B2_param_mem (by norm_num : (1:ℝ) ≤ 1) (by norm_num) q
  have hOAnn (q : attachingRegion) : handleToEuc4 q.1 ∈ cdx25B_openAnnulus := by
    refine ⟨(hAnn q).1,?_,(hAnn q).2.2⟩
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1,q.1.2.1))).1‖ < 3/2
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,mem_sphere_zero_iff_norm.mp q.2]
    norm_num
  have hVjoinSeam (q : attachingRegion) : E.F (handleToEuc4 q.1) ∈ V_join := by
    have he : E.F (handleToEuc4 q.1) ∈ E.F '' cdx25B_annulus := ⟨_,hAnn q,rfl⟩
    refine ⟨hRoomSub (Or.inr he),?_⟩
    rintro ((hc|he')|hs)
    · exact Set.disjoint_left.mp hOpen ⟨_,hOAnn q,rfl⟩ hc
    · exact Set.disjoint_left.mp hExact he he'
    · exact Set.disjoint_left.mp hSphere he hs
  obtain ⟨C,hCin,hCout,hCSub,hCOpen⟩ := cdx25B2_join_annuli A E hVjoin hMatch hSep hVjoinSeam
  have hCW : C.F '' cdx25B_annulus ⊆ Room := hCSub.trans
    (union_subset (union_subset (subset_union_left.trans hRoomSub) inter_subset_left)
      (subset_union_right.trans hRoomSub))
  have hVjoinClear : Disjoint V_join (Z ∪ Srange) := Set.disjoint_left.mpr fun _ hv => hv.2
  have hCCar : Disjoint (C.F '' cdx25B_openAnnulus) Zcar :=
    (Disjoint.union_left (Disjoint.union_left hACar
      (hVjoinClear.mono_right (subset_union_left.trans subset_union_left))) hOpen).mono_left hCOpen
  have hCExact : Disjoint (C.F '' cdx25B_annulus) (Kobs ∪ Zexact) :=
    (Disjoint.union_left (Disjoint.union_left hAExact
      (hVjoinClear.mono_right (subset_union_right.trans subset_union_left))) hExact).mono_left hCSub
  have hCSphere : Disjoint (C.F '' cdx25B_annulus)
      (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) :=
    (Disjoint.union_left (Disjoint.union_left hASphere
      (hVjoinClear.mono_right ((Set.image_subset_range _ _).trans subset_union_right)))
      (hSphere.mono_right (Set.image_subset_range _ _))).mono_left hCSub
  let V_cap := Room ∩ Zᶜ
  have hVcap : IsOpen V_cap := hRoom.inter hZ.isOpen_compl
  have hVcapClear : Disjoint V_cap Z := Set.disjoint_left.mpr fun _ hv => hv.2
  have hCapSeam : Set.range (s31cFramedDiskBoundaryFlip Sph.b_punc flipW).map ⊆ V_cap := by
    rintro _ ⟨q,rfl⟩
    rw [← hAIn q]
    have hAq : A.F (handleToEuc4 q.1) ∈ A.F '' cdx25B_annulus := ⟨_,hAnn q,rfl⟩
    exact ⟨hRoomSub (Or.inl hAq),fun h => h.elim
      (Set.disjoint_left.mp hACar hAq) (Set.disjoint_left.mp hAExact hAq)⟩
  have hAnnData : Nonempty (Cdx25BWideAnnulusData B x j (s31c_smoothCap_flipNormal Sph.D_sph flipW)) := ⟨{
    U := C.U
    F := C.F
    hU_open := C.hU
    hAnn_sub := C.hSub
    hF_cd := C.hcd
    hF_bij := C.hbij
    hF_inj := C.hinj
    hIn := fun q => (hCin q).trans (hAIn q)
    hOut := fun q => (hCout q).trans (hOut q)
    hDisj_sphere := by
      rw [s31c_smoothCap_flipNormal_open_eq]
      exact hCSphere.symm
    V := V_cap
    hV_open := hVcap
    hV_seam := hCapSeam
    hAnn_K := (hCExact.mono_right subset_union_left).union_left
      (hVcapClear.mono_right (subset_union_left.trans subset_union_right))
    hOpen_clear := hCCar.union_left (hVcapClear.mono_right subset_union_left)
    hAnn_exact := (hCExact.mono_right subset_union_right).union_left
      (hVcapClear.mono_right (subset_union_right.trans subset_union_right))
    merTube := Room
    hAnn_mer := union_subset hCW inter_subset_left
    hMer_small := hRoomSmall }⟩
  obtain ⟨A'⟩ := hAnnData
  exact cdx25B2_wide_coreEntry_of_flipped_annulus B x j Sph flipW A' 

end Pointwise
#print axioms cdx25B_wide_coreEntry_of_regular_exit
end Poincare4DModern.Core
