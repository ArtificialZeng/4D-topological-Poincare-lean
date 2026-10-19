import Poincare4D.FrontierOpen
import Poincare4D.FiniteAttachmentAtlas
import Poincare4D.SigmaAdjunction
import DifferentialGeometry.Topology.Attachment.Reparametrization

/-! Regrouping the actual one-level frontier attachment is a proved
homeomorphism to the disjoint family of actual one-parent attachments. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.FiniteBranchingPlumbingTower
open Set Topology Function ContinuousMap DifferentialGeometry.Topology
variable (T:LevelTree)

def sigmaAssocHomeomorph {I:Type*} {J:I→Type*} (X:∀i,J i→Type*)
    [∀i j,TopologicalSpace (X i j)] : (Σa:Σi,J i,X a.1 a.2)≃ₜΣi,Σj,X i j :=
  (Equiv.sigmaAssoc X).toHomeomorphOfContinuousOpen
    (continuous_sigma (fun a=>by
      change Continuous (fun x:X a.1 a.2=>(⟨a.1,⟨a.2,x⟩⟩:Σi,Σj,X i j))
      exact (@continuous_sigmaMk I (fun i=>Σj,X i j) (fun _=>inferInstance) a.1).comp
        (@continuous_sigmaMk (J a.1) (X a.1) (fun _=>inferInstance) a.2)))
    (isOpenMap_sigma.mpr (fun a=>by
      change IsOpenMap (fun x:X a.1 a.2=>(⟨a.1,⟨a.2,x⟩⟩:Σi,Σj,X i j))
      exact (@IsOpenEmbedding.sigmaMk I (fun i=>Σj,X i j) (fun _=>inferInstance) a.1).isOpenMap.comp
        (@IsOpenEmbedding.sigmaMk (J a.1) (X a.1) (fun _=>inferInstance) a.2).isOpenMap))

def nodeChildCount (d:ℕ) (v:Vertex T d) (k:Fin (T.kinkCount d v)) := childCount T d ⟨v,k⟩
def nodeChildSign (d:ℕ) (v:Vertex T d) (k:Fin (T.kinkCount d v)) : Fin (nodeChildCount T d v k)→Bool :=
  childSign T d ⟨v,k⟩
abbrev NodeModel (d:ℕ) (v:Vertex T d) :=
  FiniteKinkActualChildren.Next (T.sign d v) (nodeChildCount T d v) (nodeChildSign T d v)
abbrev ModelStage (d:ℕ) :=
  FiniteKinkMarkedAttachment.Space (childSign T d) (attachingFamily T d)

def modelHomeomorph (d:ℕ) : ModelStage T d≃ₜΣv:Vertex T d,NodeModel T d v :=
  (adjunctionHomeomorphOfCellEquiv (FiniteKinkMarkedAttachment.childMark (childSign T d))
    (frontierMark T d)
    (sigmaAssocHomeomorph (fun v k=>FiniteKinkPlumbing.Space (childSign T d ⟨v,k⟩)))).trans
      ((adjunctionHomeomorphOfBoundaryEquiv
        (SigmaAdjunction.cell (fun v=>FiniteKinkMarkedAttachment.childMark (nodeChildSign T d v)))
        (SigmaAdjunction.lower (fun v=>FiniteKinkMarkedAttachment.parentMark
          (FiniteKinkActualChildren.attachMap (T.sign d v) (nodeChildCount T d v))))
        (Equiv.sigmaAssoc (fun v k=>FiniteKinkPorts.OuterTorus (childCount T d ⟨v,k⟩)))).trans
          (SigmaAdjunction.homeomorph
            (fun v=>FiniteKinkMarkedAttachment.childMark (nodeChildSign T d v))
            (fun v=>FiniteKinkMarkedAttachment.parentMark
              (FiniteKinkActualChildren.attachMap (T.sign d v) (nodeChildCount T d v)))))

theorem modelHomeomorph_cell (d:ℕ) (v:Vertex T d) (k:Fin (T.kinkCount d v))
    (x:FiniteKinkPlumbing.Space (childSign T d ⟨v,k⟩)) :
    modelHomeomorph T d (FiniteKinkMarkedAttachment.childrenInclusion (childSign T d)
      (attachingFamily T d) ⟨⟨v,k⟩,x⟩)=
      ⟨v,FiniteKinkActualChildren.childInclusion (T.sign d v) (nodeChildCount T d v) (nodeChildSign T d v) k x⟩ := rfl
theorem modelHomeomorph_lower (d:ℕ) (v:Vertex T d) (x:FiniteKinkPlumbing.Space (T.sign d v)) :
    modelHomeomorph T d (FiniteKinkMarkedAttachment.parentInclusion (childSign T d)
      (attachingFamily T d) ⟨v,x⟩)=
      ⟨v,FiniteKinkActualChildren.parentInclusion (T.sign d v) (nodeChildCount T d v) (nodeChildSign T d v) x⟩ := rfl
end Poincare4D.FiniteBranchingPlumbingTower
