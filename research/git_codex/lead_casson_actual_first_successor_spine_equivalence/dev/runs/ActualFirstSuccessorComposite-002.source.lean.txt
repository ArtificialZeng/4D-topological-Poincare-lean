import ActualUpperParentTree
import ActualUpperFirstModel

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteKinkParentReplacement (inclusion projection)
open FiniteChildrenCollarAbsorption (outerMap)
open FiniteChildTraceHomotopy (componentConstants)
open PlacementContractR3 (rootMark RootTorus)

variable (T : LevelTree) (v : Vertex T 6)

def firstEmbeddedNormalizedMap : C(FirstSuccessorComplex T v,FirstNormalizedSpan T v) :=
  (firstNormalizedEquiv T v).toFun.comp (firstSuccessorComplexMap T v)

def firstSuccessorParentCell (p : FirstParentTree T v) : FirstSuccessorComplex T v :=
  adjunctionCell (firstParentTreeLeaf T v) (firstChildComplexTip T v) p

def firstSuccessorChildCell (x : FirstChildComplex T v) : FirstSuccessorComplex T v :=
  adjunctionLower (i := firstParentTreeLeaf T v) (firstChildComplexTip T v) x

def firstSuccessorGraphCell (z : FirstGraphFamily T v) : FirstSuccessorComplex T v :=
  firstSuccessorChildCell T v (adjunctionLower (i := collarArcFoot T v) (innerGraphTip T v) z)

def firstSuccessorCollarCell (w : BranchVertex T v 1) (t : I) : FirstSuccessorComplex T v :=
  firstSuccessorChildCell T v (adjunctionCell (collarArcFoot T v) (innerGraphTip T v) (w,t))

theorem firstEmbeddedNormalizedMap_parent (p : FirstParentTree T v) :
    firstEmbeddedNormalizedMap T v (firstSuccessorParentCell T v p) =
      lower (componentConstants (FirstSign T v)) (firstGraphMark T v)
        (projection (T.sign 6 v) (firstParentTreeMap T v p)) :=
  firstNormalizedEquiv_parent T v _

theorem firstEmbeddedNormalizedMap_graph (z : FirstGraphFamily T v) :
    firstEmbeddedNormalizedMap T v (firstSuccessorGraphCell T v z) =
      cell (componentConstants (FirstSign T v)) (firstGraphMark T v)
        (mappingCylinderOriginal (componentConstants (FirstSign T v))
          ⟨z.1,inclusion (FirstSign T v z.1) z.2⟩) :=
  firstNormalizedEquiv_child T v _

/-- The literal path of the normalized physical collar, including the
reversed parent-mark motion after its cylinder segment. -/
theorem firstEmbeddedNormalizedMap_collar (w : BranchVertex T v 1) (t : I) :
    firstEmbeddedNormalizedMap T v (firstSuccessorCollarCell T v w t) =
      HomotopicChildAttachment.traceSpanEquiv (FirstSign T v) (firstGraphMark T v)
        (firstGraphSpanEquiv T v
          (((HomotopicParentAttachment.cylinder (outerMap (FirstSign T v))
              ((inclusion (T.sign 6 v)).comp (firstGraphMark T v))).trans
            (HomotopicParentAttachment.parentHomotopy (outerMap (FirstSign T v))
              ((inclusion (T.sign 6 v)).comp (firstGraphMark T v))
                (firstParentMotion T v)).symm) (t,⟨w,axisMark (FirstCount T v w)⟩))) := by
  change firstNormalizedEquiv T v (firstCollarArc T v w t) = _
  let i := outerMap (FirstSign T v)
  let a : FirstTrace T v := ⟨w,axisMark (FirstCount T v w)⟩
  let z : FirstSpan T v := cell i (firstParentMark T v) (mappingCylinderProduct i (a,t))
  change HomotopicChildAttachment.traceSpanEquiv (FirstSign T v) (firstGraphMark T v)
    (firstGraphSpanEquiv T v
      (HomotopicParentAttachment.spanEquiv i (firstParentMotion T v)
        ((firstSpanHomeomorph T v).symm (firstSpanHomeomorph T v z)))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem firstSuccessorCollarCell_zero (w : BranchVertex T v 1) :
    firstSuccessorCollarCell T v w 0 = firstSuccessorGraphCell T v (innerGraphTip T v w) :=
  congrArg (firstSuccessorChildCell T v)
    (adjunction_coherence (collarArcFoot T v) (innerGraphTip T v) w)

theorem firstSuccessorCollarCell_one (w : BranchVertex T v 1) :
    firstSuccessorCollarCell T v w 1 = firstSuccessorParentCell T v (firstParentTreeLeaf T v w) :=
  (adjunction_coherence (firstParentTreeLeaf T v) (firstChildComplexTip T v) w).symm

theorem firstEmbeddedNormalizedMap_collar_zero (w : BranchVertex T v 1) :
    firstEmbeddedNormalizedMap T v (firstSuccessorCollarCell T v w 0) =
      cell (componentConstants (FirstSign T v)) (firstGraphMark T v)
        (mappingCylinderOriginal (componentConstants (FirstSign T v))
          ⟨w,inclusion (FirstSign T v w) (axisGraphEndpoint (FirstSign T v w))⟩) := by
  rw [firstSuccessorCollarCell_zero, firstEmbeddedNormalizedMap_graph]
  rfl

theorem firstEmbeddedNormalizedMap_collar_one (w : BranchVertex T v 1) :
    firstEmbeddedNormalizedMap T v (firstSuccessorCollarCell T v w 1) =
      lower (componentConstants (FirstSign T v)) (firstGraphMark T v)
        (projection (T.sign 6 v) (firstParentMark T v ⟨w,axisMark (FirstCount T v w)⟩)) := by
  rw [firstSuccessorCollarCell_one, firstEmbeddedNormalizedMap_parent, firstParentTreeMap_leaf]

end Poincare4D.ActualMitosis
