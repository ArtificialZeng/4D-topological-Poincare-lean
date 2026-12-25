import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_03F_SimultaneousEmptyBranches4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
Actual mixed Stage-2 assembly. The given positive-puncture branches
must already satisfy their geometric requirements and must be contained
in a closed obstacle that avoids the zero-puncture branches' original
cores and entire attaching rims. The zero-puncture branches themselves
are now constructed, jointly, rather than being an input to assembly.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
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


/-- All individual geometric obligations of a direct parallel branch,
with half-radius clearance. Inter-branch conditions are checked separately. -/
def CdxSolUltraHalfBranchOK
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (H : SmoothModelGrope4D (extra05E_sub25_parBdry x) 1) : Prop :=
  (H.bodyCarrier ∩ (S1.T x.1).stage.toThickened.thickening = Set.range (extra05E_sub25_parBdry x).map) ∧
  (Sub24V3BStageClearAt H.stage (1/2 : ℝ) (v6StepDKbB Qv)) ∧
  (∀ i, (H.childA i).disc.doublePoints.Finite) ∧
  (∀ i, (H.childB i).disc.doublePoints.Finite) ∧
  (∀ i, CdxUltra25TopCapGood (sep := sep) (H.childA i)) ∧
  (∀ i, CdxUltra25TopCapGood (sep := sep) (H.childB i)) ∧
  (HasControlDiameter r (extra05E_r1BodyRadius η_fill) H.bodyCarrier) ∧
  (HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) (H.bodyCarrier ∪ H.openCapsCarrier)) ∧
  (∀ l, x.1 ≠ l → Disjoint H.bodyCarrier (S1.T l).stage.toThickened.thickening) ∧
  (Disjoint (H.bodyCarrier ∪ H.openCapsCarrier) (s2bLocalFillGropeUnion S1)) ∧
  (∀ l, Disjoint H.openCapsCarrier (S1.T l).stage.toThickened.thickening) ∧
  (Disjoint (H.bodyCarrier ∪ H.openCapsCarrier) ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf)) ∧
  (∀ l, x.1 ≠ l → Disjoint (H.bodyCarrier ∪ H.openCapsCarrier) (Set.range (Qv.Q.S.outerCollar l).collarMap)) ∧
  (∀ m, Disjoint H.bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
  (∀ m, Disjoint H.bodyCarrier ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent))

abbrev CdxSolUltraHalfBranch
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :=
  {H : SmoothModelGrope4D (extra05E_sub25_parBdry x) 1 //
    CdxSolUltraHalfBranchOK (sep := sep) x H}

/-- The embedded actual cap provides the whole individual package,
not just body clearance. Both top-cap families are constructed by
the compiled embedded-grope factory. -/
theorem cdxSolUltra_halfBranch_of_embedded
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (E : Extra05ESub25EmbeddedBody G x)
    (hEOpen : Disjoint (E.C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (v0AllCapBdy Qv)) :
    ∃ B : CdxSolUltraHalfBranch (sep := sep) x,
      B.1.bodyCarrier ∪ B.1.openCapsCarrier ⊆ Set.range E.C.disc.framing := by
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

  have hExt := E.hRange_clear_ext.mono_left hBO
  have hBranchSmall : HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill)
      (Set.range E.C.disc.framing) := by
    have hh := (extra05E_sub25_fullBranch_small η_fill (ι_c := Empty) hBody
      (C_top := Empty.elim) (fun i => i.elim) (fun i => i.elim)).2
    exact hh.mono subset_union_left
  refine ⟨⟨H, hSeam, hV, hFA, hFB, hGA, hGB, hBody.mono hB, hBranchSmall.mono hBO,
    (fun l hl => (E.hRange_clear_ext.mono_left hB).mono_right
      (SwarmV5Close.v5cStage1ExtObstacle_foreign_stage1_sub S1 hl)),
    hExt.mono_right (cdx25p1_localFillGrope_sub_ext (S1 := S1) x.1), ?_,
    hExt.mono_right (SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 x.1),
    (fun l hl => hExt.mono_right (SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 hl)),
    (fun m => (E.hRange_clear_exact m).mono_left hB),
    (fun m => (E.hRange_clear_crescent m).mono_left hB)⟩,hBO⟩
  intro l
  by_cases hl : x.1 = l
  · subst l
    exact E.hOpen_lower.mono_left (hO.trans (Set.image_mono (by exact fun _ hp => hp.1)))
  · exact (E.hRange_clear_ext.mono_left (hO.trans (Set.image_subset_range _ _))).mono_right
      (SwarmV5Close.v5cStage1ExtObstacle_foreign_stage1_sub S1 hl)

/-- On a mixed actual selection, only the inhabited-puncture branches
must be supplied by a positive-genus construction. The closed dynamic
envelope protects the original zero-puncture cores/attaching frames.
Every zero-puncture branch, and the final same-handoff invariant, is
constructed by the proof. -/
theorem cdxSolUltra_controlledInvariant_of_positiveBranches
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
        cdxUltra25B_angularReserveUnion Qv) S1)
    (Sel : Extra05EPunctureSelection G)
    (Bpos : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      CdxSolUltraHalfBranch (sep := sep) x.1)
    (hPosPW : Pairwise (Disjoint on fun x => (Bpos x).1.bodyCarrier))
    (hPosOpen : ∀ x y, x ≠ y → Disjoint (Bpos x).1.openCapsCarrier (Bpos y).1.bodyCarrier)
    (Z : Set M) (hZ : IsClosed Z)
    (hPosZ : ∀ x, (Bpos x).1.bodyCarrier ∪ (Bpos x).1.openCapsCarrier ⊆ Z)
    (hZCore : ∀ x, Sel.P x = ∅ → Disjoint (Set.range (G.C x).disc.core) Z)
    (hZBdy : ∀ x, Sel.P x = ∅ → Disjoint (Set.range (extra05E_sub25_parBdry x).map) Z) :
    ∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2 := by
  classical
  let I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  let I0 := {x : I // Sel.P x = ∅}
  let I1 := {x : I // Sel.P x ≠ ∅}
  have hc := (v0Stage1ClearV3_closedLoc_mono_Z Set.subset_union_left hClear).1
  obtain ⟨E,hEPW,_,hEZ,_,hEOpen⟩ := cdxSolUltra_simultaneous_emptyBranch_embedded
    hFull probe hc.1 hc.2.1 Sel Z hZ hZCore hZBdy
  choose B0 hB0 using fun x : I0 => cdxSolUltra_halfBranch_of_embedded x.1 (E x) (hEOpen x)
  let B (x : I) : CdxSolUltraHalfBranch (sep := sep) x :=
    if h : Sel.P x = ∅ then B0 ⟨x,h⟩ else Bpos ⟨x,h⟩
  have hBzero (x : I) (h : Sel.P x = ∅) : B x = B0 ⟨x,h⟩ := dite_eq_left h
  have hBpos (x : I) (h : Sel.P x ≠ ∅) : B x = Bpos ⟨x,h⟩ := dite_eq_right h
  have cross (x y : I0) (hne : x ≠ y) :
      Disjoint ((B0 x).1.bodyCarrier ∪ (B0 x).1.openCapsCarrier)
        ((B0 y).1.bodyCarrier ∪ (B0 y).1.openCapsCarrier) :=
    (hEPW hne).mono (hB0 x) (hB0 y)
  have cross01 (x : I0) (y : I1) :
      Disjoint ((B0 x).1.bodyCarrier ∪ (B0 x).1.openCapsCarrier)
        ((Bpos y).1.bodyCarrier ∪ (Bpos y).1.openCapsCarrier) :=
    (hEZ x).mono (hB0 x) (hPosZ y)
  have hPw : Pairwise (Disjoint on fun x : I => (B x).1.bodyCarrier) := by
    intro x y hne
    change Disjoint (B x).1.bodyCarrier (B y).1.bodyCarrier
    by_cases hx : Sel.P x = ∅ <;> by_cases hy : Sel.P y = ∅
    · rw [hBzero x hx,hBzero y hy]
      exact (cross ⟨x,hx⟩ ⟨y,hy⟩ (fun h => hne (congrArg Subtype.val h))).mono subset_union_left subset_union_left
    · rw [hBzero x hx,hBpos y hy]
      exact (cross01 ⟨x,hx⟩ ⟨y,hy⟩).mono subset_union_left subset_union_left
    · rw [hBpos x hx,hBzero y hy]
      exact (cross01 ⟨y,hy⟩ ⟨x,hx⟩).symm.mono subset_union_left subset_union_left
    · rw [hBpos x hx,hBpos y hy]
      exact hPosPW (fun h => hne (congrArg Subtype.val h))
  have hOp : ∀ x y : I, x ≠ y → Disjoint (B x).1.openCapsCarrier (B y).1.bodyCarrier := by
    intro x y hne
    by_cases hx : Sel.P x = ∅ <;> by_cases hy : Sel.P y = ∅
    · rw [hBzero x hx,hBzero y hy]
      exact (cross ⟨x,hx⟩ ⟨y,hy⟩ (fun h => hne (congrArg Subtype.val h))).mono subset_union_right subset_union_left
    · rw [hBzero x hx,hBpos y hy]
      exact (cross01 ⟨x,hx⟩ ⟨y,hy⟩).mono subset_union_right subset_union_left
    · rw [hBpos x hx,hBzero y hy]
      exact (cross01 ⟨y,hy⟩ ⟨x,hx⟩).symm.mono subset_union_right subset_union_left
    · rw [hBpos x hx,hBpos y hy]
      exact hPosOpen _ _ (fun h => hne (congrArg Subtype.val h))
  exact sub24_07D_controlledInvariant_of_direct_v3b_branches (sep := sep)
    probe hc.1 (R_out := 1/2) (by norm_num) (by norm_num)
    (fun x => (B x).1) (fun x => (B x).2.1) (fun x => (B x).2.2.1)
    (fun x => (B x).2.2.2.1) (fun x => (B x).2.2.2.2.1) (fun x => (B x).2.2.2.2.2.1) (fun x => (B x).2.2.2.2.2.2.1)
    (fun x => (B x).2.2.2.2.2.2.2.1) (fun x => (B x).2.2.2.2.2.2.2.2.1) hPw
    (fun x => (B x).2.2.2.2.2.2.2.2.2.1) (fun x => (B x).2.2.2.2.2.2.2.2.2.2.1) (fun x => (B x).2.2.2.2.2.2.2.2.2.2.2.1)
    hOp (fun x => (B x).2.2.2.2.2.2.2.2.2.2.2.2.1) (fun x => (B x).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (fun x => (B x).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun x => (B x).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

#print axioms cdxSolUltra_halfBranch_of_embedded
#print axioms cdxSolUltra_controlledInvariant_of_positiveBranches

end Poincare4DModern.Core
