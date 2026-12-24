import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_04A_CoreOnlyPositiveTopCapClearance4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
The global top-cap avoidance from the positive branch bodies and the
original zero-selection cores reduces to open-core avoidance. All
thinning is simultaneous in the original fixed family, preserving
the stage on every branch. No finite-global-index hypothesis is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section CoreBdy
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {L : Set M} {b : FramedDiskBoundary M L}

theorem cdxSolUltra_capCore_disj_of_openCore_and_attaching
    (C : SmoothCap4D b) {Z : Set M}
    (hCore : Disjoint (C.disc.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) Z)
    (hBdy : Disjoint (Set.range b.map) Z) :
    Disjoint (Set.range C.disc.core) Z := by
  rw [Set.disjoint_left]
  rintro y ⟨u,rfl⟩ hy
  by_cases hu : (u : Euc2) ∈ OpenD2
  · exact Set.disjoint_left.mp hCore ⟨u,hu,rfl⟩ hy
  · have h1 : ‖(u : Euc2)‖ = 1 := le_antisymm
      (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt fun ht => hu (mem_ball_zero_iff.mpr ht))
    let p : attachingRegion := ⟨(u,⟨0,mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
    exact Set.disjoint_left.mp hBdy ⟨p, (C.disc.agrees_boundary p).symm⟩ hy
end CoreBdy

section ActualFamily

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
local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq

/-- The static obstacles for thinning actual positive branch top caps:
foreign positive bodies and all original zero-selection cores. -/
def cdxSolUltra_positiveCapForeignObstacle
    (Sel : Extra05EPunctureSelection G)
    (Bpos : ∀ x : {x : I // Sel.P x ≠ ∅}, CdxSolUltraHalfBranch (sep := sep) x.1)
    (x : {x : I // Sel.P x ≠ ∅}) : Set M :=
  (⋃ y : {y : {x : I // Sel.P x ≠ ∅} // y ≠ x}, (Bpos y.1).1.bodyCarrier) ∪
    (⋃ y : {x : I // Sel.P x = ∅}, Set.range (G.C y.1).disc.core)

/-- The foreign obstacle is closed, with no assumption of a finite
branch index or a supplied closed enlargement. -/
theorem cdxSolUltra_positiveCapForeignObstacle_closed
    (Sel : Extra05EPunctureSelection G)
    (Bpos : ∀ x : {x : I // Sel.P x ≠ ∅}, CdxSolUltraHalfBranch (sep := sep) x.1)
    (x : {x : I // Sel.P x ≠ ∅}) :
    IsClosed (cdxSolUltra_positiveCapForeignObstacle Sel Bpos x) := by
  have hLoc := (cdxSolUltra_positiveBranchCarrier_locallyFinite_closed Sel Bpos).1
  have hLocB : LocallyFinite (fun y : {x : I // Sel.P x ≠ ∅} => (Bpos y).1.bodyCarrier) :=
    hLoc.subset (fun _ => subset_union_left)
  have hLocE : LocallyFinite (fun y : {x : I // Sel.P x = ∅} => Set.range (G.C y.1).disc.core) :=
    (G.lf.comp_injective (Subtype.val_injective (p := fun y : I => Sel.P y = ∅))).subset
      (fun y => (G.C y.1).disc.range_core_subset)
  apply IsClosed.union
  · exact (hLocB.comp_injective (Subtype.val_injective (p := fun y : {x : I // Sel.P x ≠ ∅} => y ≠ x))).isClosed_iUnion
      (fun y => (Bpos y.1).1.isCompact_bodyCarrier.isClosed)
  · exact hLocE.isClosed_iUnion
      (fun y => (isCompact_range (G.C y.1).disc.core.continuous).isClosed)

theorem cdxSolUltra_positiveBody_disj_foreignObstacle
    (Sel : Extra05EPunctureSelection G)
    (Bpos : ∀ x : {x : I // Sel.P x ≠ ∅}, CdxSolUltraHalfBranch (sep := sep) x.1)
    (hPosPW : Pairwise (Disjoint on fun x => (Bpos x).1.bodyCarrier))
    (hEmpBody : ∀ x : {x : I // Sel.P x = ∅}, ∀ y : {x : I // Sel.P x ≠ ∅},
      Disjoint (Set.range (G.C x.1).disc.core) (Bpos y).1.bodyCarrier)
    (x : {x : I // Sel.P x ≠ ∅}) :
    Disjoint (Bpos x).1.bodyCarrier (cdxSolUltra_positiveCapForeignObstacle Sel Bpos x) :=
  Disjoint.union_right
    (disjoint_iUnion_right.mpr (fun y => hPosPW (fun h => y.2 h.symm)))
    (disjoint_iUnion_right.mpr (fun y => (hEmpBody y x).symm))

/-- Literal simultaneous replacement of actual positive children.
The hypothesis is only open core clearance from the static obstacle
on each side. The same full framed cap boundaries are maintained, and
the new positive branches satisfy all interbranch clearance needed
by the mixed assembly theorem. -/
theorem cdxSolUltra_positiveBranches_topCapCoreClear_upgrade
    (Sel : Extra05EPunctureSelection G)
    (Bpos : ∀ x : {x : I // Sel.P x ≠ ∅}, CdxSolUltraHalfBranch (sep := sep) x.1)
    (hPosPW : Pairwise (Disjoint on fun x => (Bpos x).1.bodyCarrier))
    (hEmpBody : ∀ x : {x : I // Sel.P x = ∅}, ∀ y : {x : I // Sel.P x ≠ ∅},
      Disjoint (Set.range (G.C x.1).disc.core) (Bpos y).1.bodyCarrier)
    (hA : ∀ x j, Disjoint (((Bpos x).1.childA j).disc.core ''
      {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) (cdxSolUltra_positiveCapForeignObstacle Sel Bpos x))
    (hB : ∀ x j, Disjoint (((Bpos x).1.childB j).disc.core ''
      {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) (cdxSolUltra_positiveCapForeignObstacle Sel Bpos x)) :
    ∃ Dpos : ∀ x : {x : I // Sel.P x ≠ ∅}, CdxSolUltraHalfBranch (sep := sep) x.1,
      (∀ x, (Dpos x).1.stage = (Bpos x).1.stage) ∧
      (∀ x, (Dpos x).1.bodyCarrier = (Bpos x).1.bodyCarrier) ∧
      (∀ x, (Dpos x).1.openCapsCarrier ⊆ (Bpos x).1.openCapsCarrier) ∧
      Pairwise (Disjoint on fun x => (Dpos x).1.bodyCarrier) ∧
      (∀ x y, x ≠ y → Disjoint (Dpos x).1.openCapsCarrier (Dpos y).1.bodyCarrier) ∧
      (∀ x : I, Sel.P x = ∅ → ∀ y : {x : I // Sel.P x ≠ ∅},
        Disjoint (Set.range (G.C x).disc.core) ((Dpos y).1.bodyCarrier ∪ (Dpos y).1.openCapsCarrier)) := by
  have hDisj x := cdxSolUltra_positiveBody_disj_foreignObstacle Sel Bpos hPosPW hEmpBody x
  have hAllA (x : {x : I // Sel.P x ≠ ∅}) (j : Fin (Bpos x).1.stage.toThickened.genus) :
      Disjoint (Set.range ((Bpos x).1.childA j).disc.core)
        (cdxSolUltra_positiveCapForeignObstacle Sel Bpos x) := by
    apply cdxSolUltra_capCore_disj_of_openCore_and_attaching _ (hA x j)
    apply (hDisj x).mono_left
    rw [SwarmV5.swarmGuide_height1_bodyCarrier_eq]
    exact (Bpos x).1.stage.toThickened.basisA_subset j
  have hAllB (x : {x : I // Sel.P x ≠ ∅}) (j : Fin (Bpos x).1.stage.toThickened.genus) :
      Disjoint (Set.range ((Bpos x).1.childB j).disc.core)
        (cdxSolUltra_positiveCapForeignObstacle Sel Bpos x) := by
    apply cdxSolUltra_capCore_disj_of_openCore_and_attaching _ (hB x j)
    apply (hDisj x).mono_left
    rw [SwarmV5.swarmGuide_height1_bodyCarrier_eq]
    exact (Bpos x).1.stage.toThickened.basisB_subset j
  choose Dpos hStage hBody hOpen hClear using
    fun x => cdxSolUltra_halfBranch_thin_topCaps_clear x.1 (Bpos x)
      (cdxSolUltra_positiveCapForeignObstacle_closed Sel Bpos x) (hDisj x) (hAllA x) (hAllB x)
  refine ⟨Dpos,hStage,hBody,hOpen, ?_, ?_, ?_⟩
  · intro x y hxy
    change Disjoint (Dpos x).1.bodyCarrier (Dpos y).1.bodyCarrier
    rw [hBody x, hBody y]
    exact hPosPW hxy
  · intro x y hxy
    rw [hBody y]
    exact (hClear x).mono_right
      ((subset_iUnion (fun z : {z : {x : I // Sel.P x ≠ ∅} // z ≠ x} => (Bpos z.1).1.bodyCarrier)
        ⟨y,fun h => hxy h.symm⟩).trans subset_union_left)
  · intro x hx y
    rw [hBody y]
    refine (hEmpBody ⟨x,hx⟩ y).union_right ((hClear y).symm.mono_left ?_)
    exact (subset_iUnion (fun z : {x : I // Sel.P x = ∅} => Set.range (G.C z.1).disc.core) ⟨x,hx⟩).trans subset_union_right

/-- Controlled Stage 2 assembly after automatic simultaneous
normal-thinning of the positive top caps. -/
theorem cdxSolUltra_controlledInvariant_of_positiveCapCoreClear
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
        cdxUltra25B_angularReserveUnion Qv) S1)
    (Sel : Extra05EPunctureSelection G)
    (Bpos : ∀ x : {x : I // Sel.P x ≠ ∅}, CdxSolUltraHalfBranch (sep := sep) x.1)
    (hPosPW : Pairwise (Disjoint on fun x => (Bpos x).1.bodyCarrier))
    (hEmpBody : ∀ x : {x : I // Sel.P x = ∅}, ∀ y : {x : I // Sel.P x ≠ ∅},
      Disjoint (Set.range (G.C x.1).disc.core) (Bpos y).1.bodyCarrier)
    (hA : ∀ x j, Disjoint (((Bpos x).1.childA j).disc.core ''
      {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) (cdxSolUltra_positiveCapForeignObstacle Sel Bpos x))
    (hB : ∀ x j, Disjoint (((Bpos x).1.childB j).disc.core ''
      {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) (cdxSolUltra_positiveCapForeignObstacle Sel Bpos x)) :
    ∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2 := by
  obtain ⟨Dpos,_,_,_,hPw,hOpen,hCore⟩ :=
    cdxSolUltra_positiveBranches_topCapCoreClear_upgrade Sel Bpos hPosPW hEmpBody hA hB
  exact cdxSolUltra_controlledInvariant_of_positiveBranches_coreAvoid hFull probe hClear Sel Dpos hPw hOpen hCore

end ActualFamily

#print axioms cdxSolUltra_capCore_disj_of_openCore_and_attaching
#print axioms cdxSolUltra_positiveCapForeignObstacle_closed
#print axioms cdxSolUltra_positiveBody_disj_foreignObstacle
#print axioms cdxSolUltra_positiveBranches_topCapCoreClear_upgrade
#print axioms cdxSolUltra_controlledInvariant_of_positiveCapCoreClear
end Poincare4DModern.Core
