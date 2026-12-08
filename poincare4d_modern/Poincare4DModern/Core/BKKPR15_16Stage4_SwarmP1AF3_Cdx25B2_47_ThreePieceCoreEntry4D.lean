import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_44_FlippedWideIncoming4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_82_ThreePieceIncomingJoin4D

/-! Exact final assembly on a single wide-body puncture. The only
remaining geometric input is the verified middle connector and
torus leg, with their full frames and separation. -/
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





theorem cdx25B2_coreEntry_of_three_piece_incoming
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k)
    {d : ℝ} (flipW : Bool) (hExit : Cdx25BWideExitReady B x j Sph d)
    (A C T : Cdx25B2RegularAnnulus M)
    {Room : Set M} (hRoom : IsOpen Room)
    (hSmall : HasControlDiameter r (cdx25B_directIncomingRadius η_fill) Room)
    (hAr : A.F '' cdx25B_annulus ⊆ Room)
    (hCr : C.F '' cdx25B_annulus ⊆ Room)
    (hTr : T.F '' cdx25B_annulus ⊆ Room) :
    let p : S2BPuncIdx Sel := ⟨x,(B.branch x).puncEquiv j⟩
    let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
    let N := (F ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_annulus
    let Z := cdxUltra25_directChildCarrierObs B x ∪ (stage3WhitneyObstacle P Qv.Q.S.F' ∪
        ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
    let S := Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}
    let Sbar := Set.range Sph.D_sph.disc.framing
    (∀ q : attachingRegion, A.F (handleToEuc4 q.1) =
      (s31cFramedDiskBoundaryFlip Sph.b_punc flipW).map q) →
    (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
      C.F (handleToEuc4 q.1)) →
    (∀ q : attachingRegion, C.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
      T.F (handleToEuc4 q.1)) →
    (∀ q : attachingRegion, T.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
      F (cdxUltra25_wideExitRawFramed d (1,q))) →
    Disjoint (A.F '' cdx25B_annulus) Z →
    Disjoint (C.F '' cdx25B_annulus) Z →
    Disjoint (T.F '' cdx25B_annulus) Z →
    Disjoint (A.F '' cdx25B_annulus) S →
    Disjoint (C.F '' cdx25B_annulus) Sbar →
    Disjoint (T.F '' cdx25B_annulus) Sbar →
    Disjoint (A.F '' cdx25B_annulus) N →
    Disjoint (C.F '' cdx25B_annulus) N →
    Disjoint (T.F '' cdx25B_openAnnulus) N →
    Disjoint (A.F '' cdx25B_openAnnulus) (C.F '' cdx25B_annulus) →
    Disjoint (A.F '' cdx25B_annulus) (T.F '' cdx25B_annulus) →
    Disjoint (C.F '' cdx25B_openAnnulus) (T.F '' cdx25B_annulus) →
    CdxUltra25WideCoreEntryCap B x ((B.branch x).bB j) := by
  intro p F N Z S Sbar hAin hAC hCT hTout hAZ hCZ hTZ hAS hCS hTS hAN hCN hTN hSepAC hSepAT hSepCT
  have hZexact : IsClosed (⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
    simp_rw [cdx25B2_exactDualCore_eq (sep := sep)]
    rw [Set.iUnion_union_distrib]
    exact (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1.union
      (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)
  have hZ : IsClosed Z := (cdxUltra25_directChildCarrierObs_isClosed B x).union
    (Qv.Q.S.isClosed_obstacleW.union hZexact)
  have hSbar : IsClosed Sbar := (isCompact_range Sph.D_sph.disc.framing.continuous).isClosed
  have hExit' := hExit
  obtain ⟨hd,hd',_,_,_,_⟩ := hExit'
  obtain ⟨hU,hSub,hcd,hbij,hinj,_,_,_,_,_,_⟩ :=
    cdxUltra25_actual_wide_meridianExitAnnulus GN B x j hd hd'
  let E : Cdx25B2RegularAnnulus M := {
    U := cdxUltra25_meridianExitAnnulusDom
    F := F ∘ cdxUltra25_meridianExitAnnulusModel d
    hU := hU, hSub := hSub, hcd := hcd, hbij := hbij, hinj := hinj.mono hSub }
  have hN : IsClosed N := (cdx25B_regular_annulus_compact E).isClosed
  obtain ⟨H,hHin,hHout,hHr,hHZ,hHS,hHN⟩ :=
    cdx25B_join_three_clear_to_shell A C T hRoom hZ hSbar hN (Set.image_subset_range _ _)
      hAr hCr hTr hAZ hCZ hTZ hAS hCS hTS hAN hCN hTN hAC hCT hSepAC hSepAT hSepCT
  have hIncoming : Cdx25B2WideFlippedIncomingCorridor B x j Sph d flipW := by
    refine ⟨H,fun q => (hHin q).trans (hAin q),fun q => (hHout q).trans (hTout q),hHN,
      hHZ.mono_right subset_union_left,hHZ.mono_right subset_union_right,hHS,hSmall.mono hHr⟩
  exact cdx25B2_wide_coreEntry_of_flipped_incoming B x j Sph flipW hExit hIncoming

end Pointwise
#print axioms cdx25B2_coreEntry_of_three_piece_incoming
end Poincare4DModern.Core
