import Poincare4D.FiniteParentCommon
import Poincare4D.SigmaAdjunction
import Poincare4D.AdjunctionReindex
import Poincare4D.ActualAttachmentBoundaryAtlas

/-! Full common open adjunction coordinates for actual finite families of
independently sized finite-kink children. Both maps are proved open embeddings
from the genuine quotient topology and the full attaching equations. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.FiniteKinkAttachmentAtlas
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing
variable {n:ℕ} (sign:Fin n→Bool) (count:Fin n→ℕ)
  (childSign:∀k,Fin (count k)→Bool)

abbrev ChildCommon := Σk:Fin n,FiniteKinkAtlas.OuterWindow (count k)
abbrev OldChildren := Σ_:Fin n,Space false
abbrev OldParents := Σk:Fin n,Space (sign k)

def childCommonMark (a:FiniteKinkMarkedAttachment.Trace count) : ChildCommon count :=
  ⟨a.1,outerCoordinateMark (count a.1) a.2⟩
def childOldSigma : ChildCommon count→OldChildren (n:=n) :=
  fun x=>⟨x.1,childOldMap (count x.1) x.2⟩
def childNewSigma : ChildCommon count→FiniteKinkMarkedAttachment.Children childSign :=
  fun x=>⟨x.1,childNewMap (childSign x.1) x.2⟩

theorem isOpenEmbedding_childOldSigma : IsOpenEmbedding (childOldSigma count) := by
  change IsOpenEmbedding (@Sigma.map (Fin n) (Fin n)
    (fun k=>FiniteKinkAtlas.OuterWindow (count k)) (fun _=>Space false) id
    (fun k=>childOldMap (count k)))
  exact (Topology.isOpenEmbedding_sigmaMap injective_id).mpr
    (fun k=>isOpenEmbedding_childOldMap (count k))

theorem isOpenEmbedding_childNewSigma : IsOpenEmbedding (childNewSigma count childSign) := by
  change IsOpenEmbedding (@Sigma.map (Fin n) (Fin n)
    (fun k=>FiniteKinkAtlas.OuterWindow (count k)) (fun k=>FiniteKinkPlumbing.Space (childSign k)) id
    (fun k=>childNewMap (childSign k)))
  exact (Topology.isOpenEmbedding_sigmaMap injective_id).mpr
    (fun k=>isOpenEmbedding_childNewMap (childSign k))

def traceEquiv : FiniteKinkMarkedAttachment.Trace count≃(Σ_:Fin n,OuterTorus) :=
  Equiv.sigmaCongrRight (fun k=>(oldTorus (count k)).toEquiv)
def oldChildMark : FiniteKinkMarkedAttachment.Trace count→OldChildren (n:=n) :=
  SigmaAdjunction.cell (fun _:Fin n=>outerMark false) ∘ traceEquiv count
def oldParentMark : FiniteKinkMarkedAttachment.Trace count→OldParents sign :=
  SigmaAdjunction.lower (fun k:Fin n=>BoundaryTubeMarking.attachMap (sign k)) ∘ traceEquiv count

theorem injective_oldChildMark : Injective (oldChildMark count) := by
  apply Injective.comp _ (traceEquiv count).injective
  rintro ⟨k,a⟩ ⟨j,b⟩ h
  have hk:k=j := congrArg Sigma.fst h
  subst j
  exact congrArg (Sigma.mk k) ((isClosedEmbedding_outerMark false).injective
    (eq_of_heq (Sigma.mk.inj h).2))

theorem injective_oldParentMark : Injective (oldParentMark sign count) := by
  apply Injective.comp _ (traceEquiv count).injective
  rintro ⟨k,a⟩ ⟨j,b⟩ h
  have hk:k=j := congrArg Sigma.fst h
  subst j
  exact congrArg (Sigma.mk k) ((BoundaryTubeMarking.isClosedEmbedding_attachMap (sign k)).injective
    (eq_of_heq (Sigma.mk.inj h).2))

theorem childOldSigma_mark (a:FiniteKinkMarkedAttachment.Trace count) :
    childOldSigma count (childCommonMark count a)=oldChildMark count a :=
  congrArg (Sigma.mk a.1) (childOldMap_mark (count a.1) a.2)
theorem childNewSigma_mark (a:FiniteKinkMarkedAttachment.Trace count) :
    childNewSigma count childSign (childCommonMark count a)=FiniteKinkMarkedAttachment.childMark childSign a := rfl
theorem oldParent_mark (a:FiniteKinkMarkedAttachment.Trace count) :
    parentOldSigma sign (parentCommonMark sign count a)=oldParentMark sign count a :=
  parentOldSigma_mark sign count a

abbrev CommonAdjunction := AdjunctionSpace (childCommonMark count) (parentCommonMark sign count)
abbrev OldAdjunction := AdjunctionSpace (oldChildMark count) (oldParentMark sign count)

def commonOldMap : CommonAdjunction sign count→OldAdjunction sign count :=
  OpenAdjunctionCoordinates.map (oldChildMark count) (oldParentMark sign count)
    (childCommonMark count) (parentCommonMark sign count) (childOldSigma count) (parentOldSigma sign)
    (childOldSigma_mark count) (oldParent_mark sign count)
def commonNewMap : CommonAdjunction sign count→FiniteKinkActualChildren.Next sign count childSign :=
  OpenAdjunctionCoordinates.map (FiniteKinkMarkedAttachment.childMark childSign)
    (FiniteKinkMarkedAttachment.parentMark (FiniteKinkActualChildren.attachMap sign count))
    (childCommonMark count) (parentCommonMark sign count) (childNewSigma count childSign) (parentNewMap sign)
    (childNewSigma_mark count childSign) (parentNewMap_mark sign count)

theorem injective_actualParentMark : Injective
    (FiniteKinkMarkedAttachment.parentMark (FiniteKinkActualChildren.attachMap sign count)) :=
  FiniteKinkMarkedAttachment.injective_parentMark _
    (fun k=>(FiniteKinkActualChildren.isClosedEmbedding_attachMap sign count k).injective)
    (FiniteKinkActualChildren.disjoint_attachMaps sign count)

theorem isOpenEmbedding_commonOldMap : IsOpenEmbedding (commonOldMap sign count) :=
  OpenAdjunctionCoordinates.isOpenEmbedding_map _ _ _ _ _ _
    (isOpenEmbedding_childOldSigma count) (isOpenEmbedding_parentOldSigma sign)
    (childOldSigma_mark count) (oldParent_mark sign count)
    (injective_oldChildMark count) (injective_oldParentMark sign count)
theorem isOpenEmbedding_commonNewMap : IsOpenEmbedding (commonNewMap sign count childSign) :=
  OpenAdjunctionCoordinates.isOpenEmbedding_map _ _ _ _ _ _
    (isOpenEmbedding_childNewSigma count childSign) (isOpenEmbedding_parentNewMap sign)
    (childNewSigma_mark count childSign) (parentNewMap_mark sign count)
    (FiniteKinkMarkedAttachment.injective_childMark childSign) (injective_actualParentMark sign count)

def oldModelHomeomorph : OldAdjunction sign count≃ₜ(Σk:Fin n,ActualPlumbingAttachment.Next (sign k) false) :=
  (AdjunctionReindex.homeomorph
    (SigmaAdjunction.cell (fun _:Fin n=>outerMark false))
    (SigmaAdjunction.lower (fun k:Fin n=>BoundaryTubeMarking.attachMap (sign k)))
    (traceEquiv count)).trans
      (SigmaAdjunction.homeomorph (fun _:Fin n=>outerMark false)
        (fun k:Fin n=>BoundaryTubeMarking.attachMap (sign k)))

theorem commonNewMap_trace (a:FiniteKinkMarkedAttachment.Trace count) :
    commonNewMap sign count childSign
      (adjunctionCell (childCommonMark count) (parentCommonMark sign count) (childCommonMark count a))=
    adjunctionCell (FiniteKinkMarkedAttachment.childMark childSign)
      (FiniteKinkMarkedAttachment.parentMark (FiniteKinkActualChildren.attachMap sign count))
      (FiniteKinkMarkedAttachment.childMark childSign a) :=
  congrArg (adjunctionCell (FiniteKinkMarkedAttachment.childMark childSign)
    (FiniteKinkMarkedAttachment.parentMark (FiniteKinkActualChildren.attachMap sign count)))
      (childNewSigma_mark count childSign a)

theorem oldModelHomeomorph_common_trace (a:FiniteKinkMarkedAttachment.Trace count) :
    oldModelHomeomorph sign count (commonOldMap sign count
      (adjunctionCell (childCommonMark count) (parentCommonMark sign count) (childCommonMark count a)))=
      ⟨a.1,ActualPlumbingAttachment.childInclusion (sign a.1) false
        (outerMark false (oldTorus (count a.1) a.2))⟩ := by
  change (⟨a.1,ActualPlumbingAttachment.childInclusion (sign a.1) false
    (childOldMap (count a.1) (outerCoordinateMark (count a.1) a.2))⟩:
      Σk:Fin n,ActualPlumbingAttachment.Next (sign k) false)=_
  rw [childOldMap_mark]

end Poincare4D.FiniteKinkAttachmentAtlas
