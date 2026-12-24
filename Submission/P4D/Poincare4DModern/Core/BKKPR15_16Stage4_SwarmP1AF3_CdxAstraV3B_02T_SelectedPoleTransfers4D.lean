import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02R_SimultaneousGuidedTransfers4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02S_ActualDonorPolePaths4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_01A1_DisjointBallsAndBands4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02_SpliceRimsTo02F1AndTopCaps4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Transfer the original selected centers to their assigned donor poles on
one cap per branch. Every retained preimage keeps its entire normal fiber. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- Each branch undergoes all its prescribed center transfers on disjoint source
disks. Incoming partner fibers, including those on the same cap, and the
original outer framings are fixed. The original double-point pairs separate,
and each resulting framed cap satisfies the round-one body diameter bound. -/
theorem cdxAstraV3B_selected_pole_transfers (D : CdxAstraV3BDonorFamily Sel) :
    ∃ C : ∀ x, SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x),
      (∀ p : S2BPuncIdx Sel, (C p.1).disc.core p.2.1 = (D.torus p).torusMap (torusChordMap 0)) ∧
      (∀ (p : S2BPuncIdx Sel) (v : ClosedD2), let y := Sel.partner p.1 p.2
        (C y.1).disc.framing (y.2,v) = (G.C y.1).disc.framing (y.2,v)) ∧
      (∀ x (q : StandardHandle), G.r_col x ≤ ‖q.1.1‖ →
        (C x).disc.framing q = (G.C x).disc.framing q) ∧
      (∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (range (C x).disc.framing)) ∧
      LocallyFinite (fun x => range (C x).disc.framing) ∧
      ∀ p : S2BPuncIdx Sel, (C p.1).disc.core p.2.1 ≠
        (C (Sel.partner p.1 p.2).1).disc.core (Sel.partner p.1 p.2).2 := by
  classical
  let I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  have move (x : I) : ∃ C : SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x),
      (∀ w : Sel.P x, C.disc.core w.1 = (D.torus ⟨x,w⟩).torusMap (torusChordMap 0)) ∧
      (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1 = x → ∀ v : ClosedD2,
        C.disc.framing ((Sel.partner p.1 p.2).2,v) = (G.C x).disc.framing ((Sel.partner p.1 p.2).2,v)) ∧
      (∀ q : StandardHandle, G.r_col x ≤ ‖q.1.1‖ → C.disc.framing q = (G.C x).disc.framing q) ∧
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) (range C.disc.framing) := by
    let b := s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x
    let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
    let _ : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
      (((isCompact_sphere (0:Euc2) 1).isClosed.preimage
        (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
    have hClosed := Qv.Q.S.isClosed_obstacleW.union
      (isCompact_range b.isEmbedding.continuous).isClosed
    obtain ⟨n,e,a,ha,hsub,hdis,hret⟩ :=
      swMultiGlue_actual_branch_crossing_balls Sel x (lam := 1) (R_lim := G.r_col x)
        zero_lt_one (by simp) (fun _ => 1) (fun _ => zero_lt_one)
    simp only [one_smul] at hsub hdis hret
    let pole (i : Fin n) := (D.torus ⟨x,e i⟩).torusMap (torusChordMap 0)
    obtain ⟨N,hN,hRoom,hDiam⟩ := cdxSolUltra_actualDonors_multiPartner_bodyRoom
      x (fun i => e i) (id : Fin n → Fin n) (fun _ => D)
    let U := N \ (stage3WhitneyObstacle P Qv.Q.S.F' ∪ range b.map)
    have hU : IsOpen U := hN.sdiff hClosed
    have hPath (i : Fin n) : JoinedIn U ((G.C x).disc.core (e i).1) (pole i) :=
      cdxAstraV3B_path_to_assigned_pole_in D ⟨x,e i⟩ hN
        (fun _ hw => hRoom (Or.inl (Or.inr (mem_iUnion.mpr ⟨i,Or.inl hw⟩))))
        (fun _ hw => hRoom (Or.inl (Or.inr (mem_iUnion.mpr ⟨i,Or.inr hw⟩))))
    obtain ⟨C,hMove,_,hFrame,hRange⟩ := cdxAstraV3B_guided_transfers_in_source_disks (G.C x)
      (fun i => (e i).1) a (fun i => (ha i).1)
      (fun i => ball_subset_closedBall.trans ((hsub i).trans (ball_subset_ball (G.hr_col x).2.le)))
      (fun i j hij => (hdis hij).mono ball_subset_closedBall ball_subset_closedBall)
      (fun _ => U) pole (fun _ => hU) (fun _ => disjoint_left.mpr fun _ hv => hv.2) hPath
    refine ⟨C, ?_, ?_, ?_, ?_⟩
    · intro w
      obtain ⟨i,rfl⟩ := e.surjective w
      exact hMove i
    · intro p hp v
      apply hFrame
      intro i
      exact le_of_not_gt (fun h => hret i p.1 p.2 hp
        (mem_closedBall_iff_norm.mpr h.le))
    · intro q hq
      apply hFrame
      intro i
      exact le_of_not_gt (fun h => (not_lt_of_ge hq) (mem_ball_zero_iff.mp
        (hsub i (mem_closedBall_iff_norm.mpr h.le))))
    · refine HasControlDiameter.mono ?_ hDiam
      intro m hm
      rcases hRange hm with hOld | hMoved
      · exact hRoom (Or.inl (Or.inl hOld))
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hMoved
        exact hi.1
  choose C hMove hKeep hCollar hDiam using move
  have hlf : LocallyFinite (fun x => range (C x).disc.framing) := by
    refine swarmW14_locallyFinite_of_hasControlDiameter_and_meet P.continuous_r P.proper_r G.lf ?_ hDiam
    intro x
    let q : StandardHandle := (⟨torusBaseE0,mem_closedBall_zero_iff.mpr norm_torusBaseE0.le⟩,
      ⟨0,mem_closedBall_self zero_le_one⟩)
    have he := hCollar x q (show G.r_col x ≤ ‖torusBaseE0‖ from (G.hr_col x).2.le.trans_eq norm_torusBaseE0.symm)
    exact ⟨_,⟨q,rfl⟩,⟨q,he.symm⟩⟩
  refine ⟨C, fun p => hMove p.1 p.2, fun p => hKeep _ p rfl, hCollar, hDiam, hlf, ?_⟩
  intro p h
  let y := Sel.partner p.1 p.2
  have hcore : (C y.1).disc.core y.2 = (G.C y.1).disc.core y.2 :=
    hKeep y.1 p rfl ⟨0,mem_closedBall_self zero_le_one⟩
  have hpole := (hMove p.1 p.2).symm.trans (h.trans hcore)
  obtain ⟨z,_,_,_,hm,_⟩ := D.properties.2.2.2.2.2 p
  let l := cdxAstra25_partnerBase Sel p
  have hth : (D.torus p).torusMap (torusChordMap 0) ∈ (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq]
    exact Or.inl hm
  apply G.open_disj y.1 y.2 (mem_ball_zero_iff.mpr
    ((Sel.partner_lt_rcol p.1 p.2).trans (G.hr_col y.1).2))
  exact Or.inl (Or.inl (mem_iUnion.mpr ⟨l,hpole ▸ hth⟩))

#print axioms cdxAstraV3B_selected_pole_transfers
end Poincare4DModern.Core
