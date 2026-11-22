import ActualFirstSuccessorComposite
import Poincare4D.FinitePinchedNullity

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteKinkCoreGraph (PinchedInterval)
open FiniteKinkFundamentalGroup (pinchedCircle)
open FiniteKinkParentReplacement (projection)
open FiniteChildTraceHomotopy (componentConstants basepoint)

variable (T : LevelTree) (v : Vertex T 6)

/-- The same normalized cone cells and parent interval, with a point for
each child body. Its map to the normalized stage uses the actual centers. -/
def firstTraceIndex : C(FirstTrace T v,BranchVertex T v 1) :=
  ⟨Sigma.fst,continuous_sigma fun _ => continuous_const⟩

abbrev FirstFilledParent :=
  Span (firstTraceIndex T v) (firstGraphMark T v)

def firstFilledParentCore (w : BranchVertex T v 1) : FirstFilledParent T v :=
  cell (firstTraceIndex T v) (firstGraphMark T v) (mappingCylinderOriginal (firstTraceIndex T v) w)

def firstNormalizedParentMap : C(PinchedInterval (T.kinkCount 6 v),FirstNormalizedSpan T v) :=
  lower (componentConstants (FirstSign T v)) (firstGraphMark T v)

def firstChildCenters : C(BranchVertex T v 1,FirstChildren T v) :=
  ⟨fun w => ⟨w,basepoint (FirstSign T v w)⟩,continuous_of_discreteTopology⟩

def firstFilledParentCylinder : C(MappingCylinder (firstTraceIndex T v), FirstNormalizedSpan T v) :=
  let i := componentConstants (FirstSign T v)
  let j := firstGraphMark T v
  mappingCylinderDesc (firstTraceIndex T v)
    ((cell i j).comp (mappingCylinderProduct i))
    (((cell i j).comp (mappingCylinderOriginal i)).comp (firstChildCenters T v))
    (fun a => by
      change cell i j (mappingCylinderProduct i (a,0)) = _
      rw [mappingCylinder_seam]
      rfl)

/-- The actual inclusion map of the cone cells and the normalized parent. -/
def firstFilledParentMap : C(FirstFilledParent T v,FirstNormalizedSpan T v) :=
  ⟨Quot.lift (Sum.elim (firstFilledParentCylinder T v) (firstNormalizedParentMap T v))
    (by
      have h (a : FirstTrace T v) :
          firstFilledParentCylinder T v (freeEnd (firstTraceIndex T v) a) =
            firstNormalizedParentMap T v (firstGraphMark T v a) :=
        seam (componentConstants (FirstSign T v)) (firstGraphMark T v) a
      rintro _ _ ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact h a
      · exact (h a).symm),
    continuous_adjunction_lift _ _ _ ((firstFilledParentCylinder T v).continuous.sumElim
      (firstNormalizedParentMap T v).continuous)⟩

theorem firstFilledParentMap_parent (p : PinchedInterval (T.kinkCount 6 v)) :
    firstFilledParentMap T v (lower (firstTraceIndex T v) (firstGraphMark T v) p) =
      firstNormalizedParentMap T v p := rfl

theorem firstFilledParentMap_cell (a : FirstTrace T v) (t : I) :
    firstFilledParentMap T v (cell (firstTraceIndex T v) (firstGraphMark T v)
      (mappingCylinderProduct (firstTraceIndex T v) (a,t))) =
      cell (componentConstants (FirstSign T v)) (firstGraphMark T v)
        (mappingCylinderProduct (componentConstants (FirstSign T v)) (a,t)) := rfl

def firstTraceCircle (w : BranchVertex T v 1) : C(loopCircle,FirstTrace T v) :=
  ⟨fun z => ⟨w,((FiniteOuterCoordinates.circleCoordinate (FirstCount T v w)).symm z,
    GlobalPlumbingCore.normalZero)⟩,
    continuous_sigmaMk.comp
      ((FiniteOuterCoordinates.circleCoordinate (FirstCount T v w)).symm.continuous.prodMk
        continuous_const)⟩

theorem firstTraceCircle_parent (w : BranchVertex T v 1) (z : loopCircle) :
    firstGraphMark T v (firstTraceCircle T v w z) =
      pinchedCircle (T.kinkCount 6 v) (firstPort T v w) z := by
  change pinchedCircle _ _ (FiniteOuterCoordinates.circleCoordinate _
    ((FiniteOuterCoordinates.circleCoordinate (FirstCount T v w)).symm z)) = _
  rw [Homeomorph.apply_symm_apply]
  rfl

/-- The zero-normal cone fills the positive generator of this precise port. -/
def firstFilledParentPortDisk (w : BranchVertex T v 1) :
    (ContinuousMap.const loopCircle (firstFilledParentCore T v w)).Homotopy
      ((lower (firstTraceIndex T v) (firstGraphMark T v)).comp
        (pinchedCircle (T.kinkCount 6 v) (firstPort T v w))) := by
  refine ((HomotopicParentAttachment.cylinder (firstTraceIndex T v) (firstGraphMark T v)).compContinuousMap
    (firstTraceCircle T v w)).cast ?_ ?_
  · rfl
  · exact ContinuousMap.ext fun z => congrArg (lower (firstTraceIndex T v) (firstGraphMark T v))
      (firstTraceCircle_parent T v w z)

theorem firstFilledParentPortDisk_apply (w : BranchVertex T v 1) (t : I) (z : loopCircle) :
    firstFilledParentPortDisk T v w (t,z) =
      cell (firstTraceIndex T v) (firstGraphMark T v)
        (mappingCylinderProduct (firstTraceIndex T v) (firstTraceCircle T v w z,t)) := rfl

theorem firstFilledParentLower_null :
    (lower (firstTraceIndex T v) (firstGraphMark T v)).Nullhomotopic := by
  apply FinitePinchedNullity.nullhomotopic_of_circle_nullhomotopic
  intro k
  obtain ⟨w,rfl⟩ := firstPort_surjective T v k
  exact ⟨firstFilledParentCore T v w,⟨(firstFilledParentPortDisk T v w).symm⟩⟩

theorem firstNormalizedParentMap_null : (firstNormalizedParentMap T v).Nullhomotopic :=
  (firstFilledParentLower_null T v).comp_right (firstFilledParentMap T v)

/-- The literal embedded tree factors through the parent in the filled
cone span. This gives a contraction in those same filled parent cells. -/
def firstProjectedParentTree : C(FirstParentTree T v,FirstFilledParent T v) :=
  (lower (firstTraceIndex T v) (firstGraphMark T v)).comp
    ((projection (T.sign 6 v)).comp (firstParentTreeMap T v))

theorem firstProjectedParentTree_null : (firstProjectedParentTree T v).Nullhomotopic :=
  (firstFilledParentLower_null T v).comp_left _

theorem firstEmbeddedNormalizedMap_parent_factors (p : FirstParentTree T v) :
    firstEmbeddedNormalizedMap T v (firstSuccessorParentCell T v p) =
      firstFilledParentMap T v (firstProjectedParentTree T v p) :=
  firstEmbeddedNormalizedMap_parent T v p

end Poincare4D.ActualMitosis
