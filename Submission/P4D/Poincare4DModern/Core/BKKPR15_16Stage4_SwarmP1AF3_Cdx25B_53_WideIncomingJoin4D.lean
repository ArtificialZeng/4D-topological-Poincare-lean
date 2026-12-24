import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_52_SphereClearExit4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_07_SphereV2Refinement4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Final direct join on the selected wide body. The actual shell-side
exit, its clearance against the sphere, the middle seam smoothing
room, and the final cap smoothing room are all constructed. Only
the incoming sphere-to-positive-exit corridor remains geometric data. -/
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




def Cdx25BWideIncomingCorridor
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k)
    (d : ℝ) : Prop :=
  let p : S2BPuncIdx Sel := ⟨x,(B.branch x).puncEquiv j⟩
  let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
  let L := F ∘ cdxUltra25_meridianExitAnnulusModel d
  ∃ A : Cdx25B2RegularAnnulus M,
    (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = Sph.b_punc.map q) ∧
    (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
      F (cdxUltra25_wideExitRawFramed d (1,q))) ∧
    Disjoint (A.F '' cdx25B_openAnnulus) (L '' cdx25B_annulus) ∧
    Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs B x) ∧
    Disjoint (A.F '' cdx25B_annulus)
      (stage3WhitneyObstacle P Qv.Q.S.F' ∪
        ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
    Disjoint (A.F '' cdx25B_annulus)
      (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
    HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A.F '' cdx25B_annulus)

def Cdx25BWideExitReady
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k)
    (d : ℝ) : Prop :=
  let p : S2BPuncIdx Sel := ⟨x,(B.branch x).puncEquiv j⟩
  let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
  let L := F ∘ cdxUltra25_meridianExitAnnulusModel d
  0 < d ∧ d ≤ 1/16 ∧
    Disjoint (L '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs B x) ∧
    Disjoint (L '' cdx25B_annulus)
      (stage3WhitneyObstacle P Qv.Q.S.F' ∪
        ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
    Disjoint (L '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing) ∧
    HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (L '' cdx25B_annulus)

theorem cdx25B_wide_exit_ready_exists
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k) :
    ∃ d : ℝ, Cdx25BWideExitReady B x j Sph d := by
  obtain ⟨d,hd,hd',hOpen,hExact,hSphere,hSmall⟩ := cdx25B_wide_exit_clear_sphere B x j Sph
  exact ⟨d,hd,hd',hOpen,hExact,hSphere,hSmall⟩

set_option maxHeartbeats 3000000 in
theorem cdx25B_wide_join_incoming_at
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k)
    {d : ℝ} (hExit : Cdx25BWideExitReady B x j Sph d)
    (hIncoming : Cdx25BWideIncomingCorridor B x j Sph d) :
    Nonempty (Cdx25BWideAnnulusData B x j Sph.D_sph) := by
  let p : S2BPuncIdx Sel := ⟨x,(B.branch x).puncEquiv j⟩
  let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
  obtain ⟨hd,hd',hOpen,hExact,hSphere,hSmall⟩ := hExit
  obtain ⟨hU,hSub,hcd,hbij,hinj,hOut,hIn,_,_,_,_⟩ :=
    cdxUltra25_actual_wide_meridianExitAnnulus GN B x j hd hd'
  let E : Cdx25B2RegularAnnulus M := {
    U := cdxUltra25_meridianExitAnnulusDom
    F := F ∘ cdxUltra25_meridianExitAnnulusModel d
    hU := hU
    hSub := hSub
    hcd := hcd
    hbij := hbij
    hinj := hinj.mono hSub }
  obtain ⟨A,hAIn,hAOut,hSep,hACar,hAExact,hASphere,hASmall⟩ := hIncoming
  have hMatch : ∀ q : attachingRegion,
      A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) = E.F (handleToEuc4 q.1) :=
    fun q => (hAOut q).trans (hIn q).symm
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
  have hCapSeam : Set.range Sph.b_punc.map ⊆ V_cap := by
    rintro _ ⟨q,rfl⟩
    rw [← hAIn q]
    have hAq : A.F (handleToEuc4 q.1) ∈ A.F '' cdx25B_annulus := ⟨_,hAnn q,rfl⟩
    exact ⟨hRoomSub (Or.inl hAq),fun h => h.elim
      (Set.disjoint_left.mp hACar hAq) (Set.disjoint_left.mp hAExact hAq)⟩
  exact ⟨{
    U := C.U
    F := C.F
    hU_open := C.hU
    hAnn_sub := C.hSub
    hF_cd := C.hcd
    hF_bij := C.hbij
    hF_inj := C.hinj
    hIn := fun q => (hCin q).trans (hAIn q)
    hOut := fun q => (hCout q).trans (hOut q)
    hDisj_sphere := hCSphere.symm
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

theorem cdx25B_wide_coreEntry_of_incoming
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k)
    {d : ℝ} (hExit : Cdx25BWideExitReady B x j Sph d)
    (hIncoming : Cdx25BWideIncomingCorridor B x j Sph d) :
    CdxUltra25WideCoreEntryCap B x ((B.branch x).bB j) := by
  obtain ⟨A⟩ := cdx25B_wide_join_incoming_at B x j Sph hExit hIncoming
  exact cdx25B_wide_coreEntry_of_annulus B x j Sph A

end Pointwise
#print axioms cdx25B_wide_exit_ready_exists
#print axioms cdx25B_wide_join_incoming_at
#print axioms cdx25B_wide_coreEntry_of_incoming
end Poincare4DModern.Core
