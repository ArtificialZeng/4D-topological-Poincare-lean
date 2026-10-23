import StageRayOverlap
import StageRaySpine
import ParametricPortSeam

/-! The original parent-child seam equations remove the compatibility input.
All original angular parameters and all times are preserved. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteStageRays
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder ActualFiniteStageOffSeam
open ActualGlobalPortRay CoreFramedTubeBridge ActualParametricPortSeamNext
open ActualParametricPortSeamProof ActualStagePositiveBlockCoverProof ActualStageRetainedBoundary
variable (T : LevelTree) (N : ℕ)

theorem localRay_parent (d : ℕ) (hd : d < N) (v : Vertex T d)
    (count : Fin (T.kinkCount d v) → ℕ) (k : Fin (T.kinkCount d v))
    (a : FiniteKinkPorts.OuterTorus (count k)) (ha : a ∈ FiniteCorrectedOuterMark.torusBoundary (count k))
    (b : LocalBoundary T N d v) (hb : b.val = explicitAttachMap (T.sign d v) count k a) (t : I) :
    localRay T N d v (b,t) = explicitAttachMap (T.sign d v) count k (radialMark t a) := by
  classical
  obtain ⟨c,hc,hray⟩ := parent_seam (T.sign d v) count (radii (T.sign d v)).W
    (radii (T.sign d v)).R (radii (T.sign d v)).scope
    (radii (T.sign d v)).inner (radii (T.sign d v)).outer k a ha
  have he : cutLift T N d v hd b = c := Subtype.ext (Subtype.ext (hb.trans hc.symm))
  simp only [localRay,dite_eq_left hd,ContinuousMap.comp_apply,ContinuousMap.coe_mk,he]
  exact hray t

theorem localRay_child (d : ℕ) (v : Vertex T d)
    (a : FiniteKinkPorts.OuterTorus (T.kinkCount d v))
    (ha : a ∈ FiniteCorrectedOuterMark.torusBoundary (T.kinkCount d v))
    (b : LocalBoundary T N d v) (hb : b.val = FiniteCorrectedOuterMark.correctedMark (T.sign d v) a)
    (t : I) :
    localRay T N d v (b,t) = FiniteCorrectedOuterMark.correctedMark (T.sign d v) (radialMark t a) := by
  classical
  by_cases hd : d < N
  · obtain ⟨c,hc,hray⟩ := child_global_seam (T.sign d v) (radii (T.sign d v)).W
      (radii (T.sign d v)).R (radii (T.sign d v)).scope
      (radii (T.sign d v)).inner (radii (T.sign d v)).outer a ha
    have he : cutLift T N d v hd b = c := Subtype.ext (Subtype.ext (hb.trans hc.symm))
    simp only [localRay,dite_eq_left hd,ContinuousMap.comp_apply,ContinuousMap.coe_mk,he]
    exact hray t
  · obtain ⟨c,hc,hray⟩ := child_block_seam (T.sign d v) a ha
    have he : positiveLift T N d v hd b = c := Subtype.ext (hb.trans hc.symm)
    simp only [localRay,dite_eq_right hd,ContinuousMap.comp_apply,ContinuousMap.coe_mk,he]
    exact hray t

/-- ACTUAL compatibility on the original seam, with no compatibility premise. -/
theorem adjacentCompatible : AdjacentCompatible T N := by
  intro d hd w b c hbc t
  obtain ⟨a,hb,hc⟩ := (InfiniteCorrected.adjacent_block_equal_iff T d w b.val c.val).mp
    (nodeBlock_eq_of_stage T N hbc)
  have hkeep := ((mem_localPiece_iff T N (d+1) w c.val).mp c.property).1
  rw [hc] at hkeep
  have ha : a ∈ FiniteCorrectedOuterMark.torusBoundary (T.kinkCount (d+1) w) :=
    (corrected_mem_incoming_iff _ a).mp hkeep
  rw [localRay_parent T N d (Nat.lt_of_succ_le hd) (T.children d w).1
      (fun _ => T.kinkCount (d+1) w) (T.children d w).2 a ha b hb t,
    localRay_child T N (d+1) w a ha c hc t]
  exact complete_corrected_seam T N d hd w (radialMark t a)

theorem rayCompatible : RayCompatible T N :=
  compatible_of_adjacent T N (adjacentCompatible T N)

/-- A genuine continuous ray on the SAME original finite Stage. -/
def actualRay : C(PositiveBoundary T N × I,Stage T N) :=
  gluedRay T N (rayCompatible T N)

def actualProjection : C(PositiveBoundary T N,Spine T N) :=
  stageProjection T N (rayCompatible T N)

theorem actualRay_one (a : PositiveBoundary T N) : actualRay T N (a,1) = a.val :=
  gluedRay_one T N (rayCompatible T N) a

theorem actualRay_zero (a : PositiveBoundary T N) :
    actualRay T N (a,0) = (actualProjection T N a).val := rfl

theorem actualRay_local (i : BlockIndex T N) (a : LocalBoundary T N i.1 i.2) (t : I) :
    actualRay T N (indexIn T N i a,t) = blockRayIn T N i (a,t) :=
  gluedRay_local T N (rayCompatible T N) i a t

end Poincare4D.ActualFiniteStageRays

#print axioms Poincare4D.ActualFiniteStageRays.rayCompatible
#print axioms Poincare4D.ActualFiniteStageRays.actualRay
