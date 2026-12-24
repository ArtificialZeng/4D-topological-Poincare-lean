import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_11_ActualDonorWallArc4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01C_AssignedDonorFreshRealWallCenters4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01A_ActualSelectionWallGuard4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Simultaneous source-local transfers to actual real-wall centers

This point-level transport uses the original selected labels, for either
partner side and in the self-hit case. All retained partner normal
disks and the original outer collar are left literally fixed; the
selected centers reach the actual corner-chart signed-wall central
points. It does not assert a whole affine wall patch or the subsequent
two handle attachments.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Classical Manifold ContDiff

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

/-- Move every selected parameter to the exact central point of the
signed wall chart at its assigned donor offset. The local source balls
are disjoint per cap, and every retained partner full fiber is fixed.
All output cap framings have the round-one body control radius. -/
theorem cdxSolV3B_actual_sourceLocal_wallCenter_transfers
    (hCorner : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (D : CdxAstraV3BDonorFamily Sel)
    (θ₀ e : S2BPuncIdx Sel → ℝ) :
    let target (p : S2BPuncIdx Sel) := swCaseAAltRealWallChart Qv
      (cdxAstra25_partnerBase Sel p) (Real.arcsin (-(8*D.num.offset p)))
      (θ₀ p) (e p) (WithLp.toLp 2 ![1,0,0,0])
    ∃ C : ∀ x, SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x),
      (∀ p, (C p.1).disc.core p.2.1 = target p) ∧
      (∀ p, target p ∈ v6StepDKbB Qv) ∧
      (∀ p, ∀ k, target p ∉ (S1.T k).stage.toThickened.thickening) ∧
      (∀ p : S2BPuncIdx Sel, ∀ v : ClosedD2, let y := Sel.partner p.1 p.2
        (C y.1).disc.framing (y.2,v) = (G.C y.1).disc.framing (y.2,v)) ∧
      (∀ x (q : StandardHandle), G.r_col x ≤ ‖q.1.1‖ →
        (C x).disc.framing q = (G.C x).disc.framing q) ∧
      (∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (range (C x).disc.framing)) ∧
      LocallyFinite (fun x => range (C x).disc.framing) ∧
      Injective (fun p : S2BPuncIdx Sel => (C p.1).disc.core p.2.1) ∧
      ∀ p : S2BPuncIdx Sel, (C p.1).disc.core p.2.1 ≠
        (C (Sel.partner p.1 p.2).1).disc.core (Sel.partner p.1 p.2).2 := by
  classical
  intro target
  let I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  have hDest (p : S2BPuncIdx Sel) :
      ∃ u : BoundaryS1,
        (D.torus p).torusMap (torusBasisBMap
          ⟨(boundaryS1ToD2 u,⟨0,mem_closedBall_self zero_le_one⟩),u.2⟩) = target p := by
    obtain ⟨⟨q,hq,hm⟩,_⟩ := cdxSolUltra_donorB_center_is_realWall hLift
      (cdxAstra25_partnerBase Sel p) false (D.num.offset_bd p)
      (D.num.width_pos p) (D.num.width_bd p) (D.torus p) (θ₀ p) (e p)
    let u : BoundaryS1 := ⟨q.1.1.1,q.2⟩
    have hq' : (⟨(boundaryS1ToD2 u,⟨0,mem_closedBall_self zero_le_one⟩),u.2⟩ : attachingRegion) = q := by
      apply Subtype.ext
      exact Prod.ext (Subtype.ext rfl) hq.symm
    exact ⟨u,by rw [hq']; exact hm⟩
  choose u hTarget using hDest
  have hWall (p : S2BPuncIdx Sel) : target p ∈ v6StepDKbB Qv :=
    (cdxSolUltra_assignedDonor_realWallCenter_clear hLift D p (θ₀ p) (e p)).1
  have hStage (p : S2BPuncIdx Sel) (k : Qv.Q.S.κ) :
      target p ∉ (S1.T k).stage.toThickened.thickening :=
    (cdxSolUltra_assignedDonor_realWallCenter_clear hLift D p (θ₀ p) (e p)).2.2.1 k
  have hTargetInj : Injective target := by
    intro p q he
    by_contra hn
    have hp := (cdxSolUltra_assignedDonor_realWallCenter_clear hLift D p (θ₀ p) (e p)).2.1
    have hq := (cdxSolUltra_assignedDonor_realWallCenter_clear hLift D q (θ₀ q) (e q)).2.1
    change target p ∈ (D.torus p).torusMap '' modelPuncturedTorus4D at hp
    change target q ∈ (D.torus q).torusMap '' modelPuncturedTorus4D at hq
    exact disjoint_left.mp (D.properties.1 hn)
      (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D hp)
      (by rw [he]; exact image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D hq)
  have move (x : I) : ∃ C : SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x),
      (∀ w : Sel.P x, C.disc.core w.1 = target ⟨x,w⟩) ∧
      (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1 = x → ∀ v : ClosedD2,
        C.disc.framing ((Sel.partner p.1 p.2).2,v) = (G.C x).disc.framing ((Sel.partner p.1 p.2).2,v)) ∧
      (∀ q : StandardHandle, G.r_col x ≤ ‖q.1.1‖ →
        C.disc.framing q = (G.C x).disc.framing q) ∧
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) (range C.disc.framing) := by
    let b := s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x
    let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
    let _ : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
      (((isCompact_sphere (0:Euc2) 1).isClosed.preimage
        (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
    have hClosed := Qv.Q.S.isClosed_obstacleW.union
      (isCompact_range b.isEmbedding.continuous).isClosed
    obtain ⟨n,idx,a,ha,hsub,hdis,hret⟩ :=
      swMultiGlue_actual_branch_crossing_balls Sel x (lam := 1) (R_lim := G.r_col x)
        zero_lt_one (by simp) (fun _ => 1) (fun _ => zero_lt_one)
    simp only [one_smul] at hsub hdis hret
    obtain ⟨N,hN,hRoom,hDiam⟩ := cdxSolUltra_actualDonors_multiPartner_bodyRoom
      x (fun i => idx i) (id : Fin n → Fin n) (fun _ => D)
    let U := N \ (stage3WhitneyObstacle P Qv.Q.S.F' ∪ range b.map)
    have hU : IsOpen U := hN.sdiff hClosed
    have hPath (i : Fin n) : JoinedIn U ((G.C x).disc.core (idx i).1) (target ⟨x,idx i⟩) := by
      rw [← hTarget ⟨x,idx i⟩]
      exact cdxSolV3B_selected_to_donorWallB_core hCorner D ⟨x,idx i⟩ (u ⟨x,idx i⟩) hN
        (fun _ hw => hRoom (Or.inl (Or.inr (mem_iUnion.mpr ⟨i,Or.inl hw⟩))))
        (fun _ hw => hRoom (Or.inl (Or.inr (mem_iUnion.mpr ⟨i,Or.inr hw⟩))))
        (fun _ hw => hRoom (Or.inr (mem_iUnion.mpr ⟨i,hw⟩)))
    obtain ⟨C,hMove,_,hFrame,hRange⟩ := cdxAstraV3B_guided_transfers_in_source_disks (G.C x)
      (fun i => (idx i).1) a (fun i => (ha i).1)
      (fun i => ball_subset_closedBall.trans ((hsub i).trans (ball_subset_ball (G.hr_col x).2.le)))
      (fun i j hij => (hdis hij).mono ball_subset_closedBall ball_subset_closedBall)
      (fun _ => U) (fun i => target ⟨x,idx i⟩) (fun _ => hU)
      (fun _ => disjoint_left.mpr fun _ hv => hv.2) hPath
    refine ⟨C,?_,?_,?_,?_⟩
    · intro w
      obtain ⟨i,rfl⟩ := idx.surjective w
      exact hMove i
    · intro p hp v
      apply hFrame
      intro i
      exact le_of_not_gt (fun h => hret i p.1 p.2 hp (mem_closedBall_iff_norm.mpr h.le))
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
  have hMove' (p : S2BPuncIdx Sel) := hMove p.1 p.2
  refine ⟨C,hMove',hWall,hStage,fun p => hKeep _ p rfl,hCollar,hDiam,hlf,?_,?_⟩
  · intro p q h
    exact hTargetInj ((hMove' p).symm.trans (h.trans (hMove' q)))
  · intro p h
    have he : (C (Sel.partner p.1 p.2).1).disc.core (Sel.partner p.1 p.2).2 =
        (G.C (Sel.partner p.1 p.2).1).disc.core (Sel.partner p.1 p.2).2 :=
      hKeep _ p rfl ⟨0,mem_closedBall_self zero_le_one⟩
    have hc := cdxSolUltra_actual_generic_openCore_clear_fullB
      (G := G) (Sel.partner p.1 p.2).1 (Sel.partner p.1 p.2).2
      ((Sel.partner_lt_rcol p.1 p.2).trans (G.hr_col _).2)
    apply hc
    rw [← he,← h,hMove' p]
    exact hWall p

#print axioms cdxSolV3B_actual_sourceLocal_wallCenter_transfers
end Poincare4DModern.Core
