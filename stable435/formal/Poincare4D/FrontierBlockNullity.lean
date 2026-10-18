import Poincare4D.StagePathConnected
import Poincare4D.BranchingModel
import Poincare4D.FiniteKinkChildrenNullhomotopy

/-! Actual successor fillings for every entire current frontier block. The
map from the genuine disjoint one-parent models into the real successor is
constructed by the quotient. No whole-stage nullity is inferred from this. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.BranchingTowerConnectivity
open Set Metric Topology Function ContinuousMap DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteBranchingPlumbingTower
variable (T:LevelTree)

def modelToSuccessor (d:ℕ) : C(ModelStage T d,Stage T (d+1)) :=
  ⟨OpenAdjunctionCoordinates.map
      (FiniteKinkMarkedAttachment.childMark (childSign T d)) (markedAttachingMap T d)
      (FiniteKinkMarkedAttachment.childMark (childSign T d)) (frontierMark T d)
      id (frontierInclusion T d) (fun _=>rfl) (fun _=>rfl),
    continuous_adjunction_lift _ _ _
      ((continuous_adjunctionCell _ _).sumElim
        ((continuous_adjunctionLower _ _).comp (frontierInclusion T d).continuous))⟩

theorem modelToSuccessor_child (d:ℕ) (x:FiniteKinkMarkedAttachment.Children (childSign T d)) :
    modelToSuccessor T d (FiniteKinkMarkedAttachment.childrenInclusion (childSign T d) (attachingFamily T d) x)=
      FiniteKinkMarkedAttachment.childrenInclusion (childSign T d) (attachingMap T d) x := rfl
theorem modelToSuccessor_parent (d:ℕ) (x:Frontier T d) :
    modelToSuccessor T d (FiniteKinkMarkedAttachment.parentInclusion (childSign T d) (attachingFamily T d) x)=
      step T d (frontierInclusion T d x) := rfl

def nodeToSuccessor (d:ℕ) (v:Vertex T d) : C(NodeModel T d v,Stage T (d+1)) :=
  (modelToSuccessor T d).comp
    (((modelHomeomorph T d).symm:C((Σw:Vertex T d,NodeModel T d w),ModelStage T d)).comp
      ⟨Sigma.mk v,@continuous_sigmaMk (Vertex T d) (NodeModel T d) (fun _=>inferInstance) v⟩)
def frontierNodeInclusion (d:ℕ) (v:Vertex T d) : C(FiniteKinkPlumbing.Space (T.sign d v),Stage T d) :=
  (frontierInclusion T d).comp
    ⟨(fun x:FiniteKinkPlumbing.Space (T.sign d v)=>(⟨v,x⟩:Frontier T d)),
      @continuous_sigmaMk (Vertex T d) (fun w=>FiniteKinkPlumbing.Space (T.sign d w))
      (fun _=>inferInstance) v⟩

/-- Exact successor child coordinates, including every seam point. -/
theorem successor_child_map (d:ℕ) (a:PortIndex T d) :
    FiniteKinkMarkedAttachment.childInclusion (childSign T d) (attachingMap T d) a=
      frontierNodeInclusion T (d+1) ((T.children d).symm a) := by
  ext x
  change adjunctionCell (FiniteKinkMarkedAttachment.childMark (childSign T d)) (markedAttachingMap T d) ⟨a,x⟩=
    adjunctionCell (FiniteKinkMarkedAttachment.childMark (childSign T d)) (markedAttachingMap T d)
      ((childFrontierHomeomorph T d).symm ⟨(T.children d).symm a,x⟩)
  apply congrArg (adjunctionCell (FiniteKinkMarkedAttachment.childMark (childSign T d)) (markedAttachingMap T d))
  apply (childFrontierHomeomorph T d).injective
  rw [Homeomorph.apply_symm_apply]
  rfl

theorem nodeToSuccessor_parent (d:ℕ) (v:Vertex T d) (x:FiniteKinkPlumbing.Space (T.sign d v)) :
    nodeToSuccessor T d v
      (FiniteKinkActualChildren.parentInclusion (T.sign d v) (nodeChildCount T d v) (nodeChildSign T d v) x)=
      step T d (frontierNodeInclusion T d v x) := by
  have he:(modelHomeomorph T d).symm
      ⟨v,FiniteKinkActualChildren.parentInclusion (T.sign d v) (nodeChildCount T d v) (nodeChildSign T d v) x⟩=
      FiniteKinkMarkedAttachment.parentInclusion (childSign T d) (attachingFamily T d) ⟨v,x⟩ := by
    apply (modelHomeomorph T d).injective
    rw [Homeomorph.apply_symm_apply]
    exact (modelHomeomorph_lower T d v x).symm
  change modelToSuccessor T d ((modelHomeomorph T d).symm
    (⟨v,FiniteKinkActualChildren.parentInclusion (T.sign d v) (nodeChildCount T d v)
      (nodeChildSign T d v) x⟩:Σw:Vertex T d,NodeModel T d w))=step T d (frontierInclusion T d ⟨v,x⟩)
  rw [he]
  rfl

theorem nodeToSuccessor_parent_map (d:ℕ) (v:Vertex T d) :
    (nodeToSuccessor T d v).comp
      (FiniteKinkActualChildren.parentInclusion (T.sign d v) (nodeChildCount T d v) (nodeChildSign T d v))=
      (step T d).comp (frontierNodeInclusion T d v) := by
  ext x
  exact nodeToSuccessor_parent T d v x

/-- Every whole current block, with all its kink circles and connecting
points, is genuinely nullhomotopic after the actual next attachment. -/
theorem frontierNode_successor_nullhomotopic (d:ℕ) (v:Vertex T d) :
    ((step T d).comp (frontierNodeInclusion T d v)).Nullhomotopic := by
  have hn:=(FiniteKinkActualChildren.parentInclusion_nullhomotopic
    (T.sign d v) (nodeChildCount T d v) (nodeChildSign T d v)).comp_right (nodeToSuccessor T d v)
  rw [nodeToSuccessor_parent_map] at hn
  exact hn

theorem frontierNode_successor_kills_fundamentalGroup (d:ℕ) (v:Vertex T d)
    (x:FiniteKinkPlumbing.Space (T.sign d v)) (g:FundamentalGroup (FiniteKinkPlumbing.Space (T.sign d v)) x) :
    FundamentalGroup.map ((step T d).comp (frontierNodeInclusion T d v)) x g=1 :=
  fundamentalGroup_map_eq_one_of_nullhomotopic _ (frontierNode_successor_nullhomotopic T d v) x g

/-- At stage zero the single-root block really is the whole stage, so
the entire first stage map, not just a component, is nullhomotopic. -/
theorem step_zero_nullhomotopic : (step T 0).Nullhomotopic := by
  let r:C(Stage T 0,FiniteKinkPlumbing.Space (T.sign 0 (rootVertex T))) :=
    ⟨fun x=>(rootFrontierHomeomorph T).symm x,(rootFrontierHomeomorph T).symm.continuous⟩
  have hn:=(frontierNode_successor_nullhomotopic T 0 (rootVertex T)).comp_left r
  have he:((step T 0).comp (frontierNodeInclusion T 0 (rootVertex T))).comp r=step T 0 := by
    ext x
    exact congrArg (step T 0) ((rootFrontierHomeomorph T).apply_symm_apply x)
  rw [he] at hn
  exact hn
end Poincare4D.BranchingTowerConnectivity
