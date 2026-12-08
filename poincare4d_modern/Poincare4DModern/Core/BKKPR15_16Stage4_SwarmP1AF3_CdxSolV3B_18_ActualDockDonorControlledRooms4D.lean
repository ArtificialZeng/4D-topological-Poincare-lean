import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_15_FullWallSegmentStaticRooms4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02_SpliceRimsTo02F1AndTopCaps4D

/-! Include the whole static wall dock and both assigned donor banks,
not just three marked points, in the same controlled branch room.
This permits full dock enlargement without spending an unaccounted
round-one body radius. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open SwarmV5

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily
    (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq)) (s2bInitCap sep) P.orient
    (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- Every full assigned donor envelope is contained in the compact
scaled corner chart, with its original retained pole included. -/
theorem cdxSolV3B_actual_donor_subset_cornerCompact
    (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel) :
    (D.torus p).torusMap '' swarmFullThickTorus4D ⊆
      (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel p)).chart.scaledEmbed '' closedBall (0:Euc4) 4 := by
  rintro _ ⟨z,hz,rfl⟩
  rw [(D.torus p).torusMap_eq]
  exact ⟨_,ball_subset_closedBall (swarmParTorusMap_mem_ball4 false
    (D.num.offset_bd p) (D.num.width_pos p) (D.num.width_bd p) hz),rfl⟩

/-- The compact full wall dock together with the full envelopes of the
two actual assigned donors fits in a single controlled star arm.
The meeting witness is the actual donor's retained pole. -/
theorem cdxSolV3B_actual_dock_twoDonor_envelope
    (R : Bool → CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel)
    {W : Set M} (hW : IsCompact W)
    (hWsub : W ⊆ (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel p)).chart.imgBall) :
    let E := W ∪ ((R false).torus p).torusMap '' swarmFullThickTorus4D ∪
      ((R true).torus p).torusMap '' swarmFullThickTorus4D
    IsCompact E ∧ HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) E ∧
      ((S1.T (cdxAstra25_partnerBase Sel p)).stage.toThickened.thickening ∩ E).Nonempty := by
  intro E
  obtain ⟨hfC,_,hfMeet⟩ := cdxSolUltra_fullDonor_controlledEnvelope (R false) p
  obtain ⟨htC,_,_⟩ := cdxSolUltra_fullDonor_controlledEnvelope (R true) p
  have hT (b : Bool) : ((R b).torus p).torusMap '' swarmFullThickTorus4D ⊆
      (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel p)).chart.imgBall :=
    (cdxSolV3B_actual_donor_subset_cornerCompact (R b) p).trans
      ((Qv.Q.cornerChart (cdxAstra25_partnerBase Sel p)).chart.scaledEmbed_subset_imgBall
        (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel p)).scale_four.le)
  refine ⟨(hW.union hfC).union htC,
    (hasControlDiameter_mono_radius (extra05E_piece_twoRoundEta_le η_fill)
      (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel p)).imgBall_small).mono
      (union_subset (union_subset hWsub (hT false)) (hT true)),?_⟩
  obtain ⟨m,hm,hf⟩ := hfMeet
  exact ⟨m,hm,Or.inl (Or.inr hf)⟩

/-- For each original source branch, one open room simultaneously
contains its full original cap, all partner cores and Stage-1 bodies,
every actual full static wall dock, and both fixed donor banks.
The exact round-one body radius is retained. -/
theorem cdxSolV3B_actual_fullDock_bodyRoom
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (W : S2BPuncIdx Sel → Set M)
    (hW : ∀ p, IsCompact (W p) ∧
      W p ⊆ (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel p)).chart.imgBall)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {n : ℕ} (u : Fin n → Sel.P x) :
    let y := fun i => (Sel.partner x (u i)).1
    ∃ N : Set M, IsOpen N ∧ HasControlDiameter r (extra05E_r1BodyRadius η_fill) N ∧
      range (G.C x).disc.framing ⊆ N ∧
      (∀ i, range (G.C (y i)).disc.core ⊆ N ∧
        (S1.T (y i).1).stage.toThickened.thickening ⊆ N ∧
        W ⟨x,u i⟩ ⊆ N ∧ ∀ b, ((R b).torus ⟨x,u i⟩).torusMap '' swarmFullThickTorus4D ⊆ N) := by
  intro y
  let E (i : Fin n) := W ⟨x,u i⟩ ∪ ((R false).torus ⟨x,u i⟩).torusMap '' swarmFullThickTorus4D ∪
    ((R true).torus ⟨x,u i⟩).torusMap '' swarmFullThickTorus4D
  have env (i : Fin n) := cdxSolV3B_actual_dock_twoDonor_envelope R ⟨x,u i⟩
    (hW ⟨x,u i⟩).1 (hW ⟨x,u i⟩).2
  have hMeet (i : Fin n) :
      (range (G.C x).disc.framing ∩ range (G.C (y i)).disc.core).Nonempty := by
    refine ⟨(G.C x).disc.core (u i).1,(G.C x).disc.range_core_subset ⟨_,rfl⟩,?_⟩
    exact ⟨(Sel.partner x (u i)).2,(Sel.partner_hit x (u i)).symm⟩
  obtain ⟨N,hN,hSub,hDiam⟩ := sub24Seal_multiPartner_bodyRoom_with_donors x y hMeet
    (id : Fin n → Fin n) E (fun i => (env i).1) (fun i => (env i).2.1) (fun i => (env i).2.2)
  refine ⟨N,hN,hDiam,subset_union_left.trans (subset_union_left.trans hSub),?_⟩
  intro i
  have ha : range (G.C (y i)).disc.core ∪ (S1.T (y i).1).stage.toThickened.thickening ⊆ N :=
    (subset_iUnion (fun j => range (G.C (y j)).disc.core ∪ (S1.T (y j).1).stage.toThickened.thickening) i).trans
      (subset_union_right.trans (subset_union_left.trans hSub))
  have hb : E i ⊆ N := (subset_iUnion E i).trans (subset_union_right.trans hSub)
  refine ⟨subset_union_left.trans ha,subset_union_right.trans ha,
    subset_union_left.trans (subset_union_left.trans hb),?_⟩
  intro b
  cases b
  · exact subset_union_right.trans (subset_union_left.trans hb)
  · exact subset_union_right.trans hb

#print axioms cdxSolV3B_actual_donor_subset_cornerCompact
#print axioms cdxSolV3B_actual_dock_twoDonor_envelope
#print axioms cdxSolV3B_actual_fullDock_bodyRoom
end Poincare4DModern.Core
