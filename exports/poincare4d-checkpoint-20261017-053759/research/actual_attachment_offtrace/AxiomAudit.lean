import AdjunctionOffTrace
import Poincare4D.ActualPlumbingAttachment

/-! The actual marked plumbing attachment has genuine open child/parent
branches off its attaching trace. The cover is proved on every quotient point;
this module does not supply the as-yet separate trace/edge chart comparisons. -/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualAttachmentOffTrace

open Set Topology GlobalSelfPlumbing
open DifferentialGeometry.Topology

abbrev ChildAway (childNegative : Bool) := AdjunctionOffTrace.CellAway (outerMark childNegative)

abbrev ParentAway (parentNegative : Bool) :=
  AdjunctionOffTrace.ParentAway (ActualPlumbingAttachment.attachingMap parentNegative)

def childAwayMap (parentNegative childNegative : Bool) :
    ChildAway childNegative → ActualPlumbingAttachment.Next parentNegative childNegative :=
  AdjunctionOffTrace.cellAwayMap (outerMark childNegative)
    (ActualPlumbingAttachment.attachingMap parentNegative)

def parentAwayMap (parentNegative childNegative : Bool) :
    ParentAway parentNegative → ActualPlumbingAttachment.Next parentNegative childNegative :=
  AdjunctionOffTrace.parentAwayMap (outerMark childNegative)
    (ActualPlumbingAttachment.attachingMap parentNegative)

@[simp] theorem childAwayMap_apply (p c : Bool) (x : ChildAway c) :
    childAwayMap p c x = ActualPlumbingAttachment.childInclusion p c x.val := rfl

@[simp] theorem parentAwayMap_apply (p c : Bool) (x : ParentAway p) :
    parentAwayMap p c x = ActualPlumbingAttachment.parentInclusion p c x.val := rfl

/-- Closedness and injectivity are the existing proved properties of the
actual marks, not additional hypotheses on the original problem. -/
theorem isOpenEmbedding_childAwayMap (p c : Bool) : IsOpenEmbedding (childAwayMap p c) :=
  AdjunctionOffTrace.isOpenEmbedding_cellAwayMap (outerMark c)
    (ActualPlumbingAttachment.attachingMap p)
    (ActualPlumbingAttachment.isClosedEmbedding_attachingMap p).injective
    (isClosedEmbedding_outerMark c).isClosed_range

theorem isOpenEmbedding_parentAwayMap (p c : Bool) : IsOpenEmbedding (parentAwayMap p c) :=
  AdjunctionOffTrace.isOpenEmbedding_parentAwayMap (outerMark c)
    (ActualPlumbingAttachment.attachingMap p)
    (isClosedEmbedding_outerMark c).injective
    (ActualPlumbingAttachment.isClosedEmbedding_attachingMap p).isClosed_range

theorem preimage_image_childAwayMap (p c : Bool) (S : Set (ChildAway c)) :
    adjunctionMk (outerMark c) (ActualPlumbingAttachment.attachingMap p) ⁻¹'
      (childAwayMap p c '' S) = Sum.inl '' (Subtype.val '' S) :=
  AdjunctionOffTrace.preimage_image_cellAwayMap (outerMark c)
    (ActualPlumbingAttachment.attachingMap p)
    (ActualPlumbingAttachment.isClosedEmbedding_attachingMap p).injective S

theorem preimage_image_parentAwayMap (p c : Bool) (S : Set (ParentAway p)) :
    adjunctionMk (outerMark c) (ActualPlumbingAttachment.attachingMap p) ⁻¹'
      (parentAwayMap p c '' S) = Sum.inr '' (Subtype.val '' S) :=
  AdjunctionOffTrace.preimage_image_parentAwayMap (outerMark c)
    (ActualPlumbingAttachment.attachingMap p) (isClosedEmbedding_outerMark c).injective S

def attachingTrace (p c : Bool) : Set (ActualPlumbingAttachment.Next p c) :=
  range (ActualPlumbingAttachment.childInclusion p c ∘ outerMark c)

theorem attachingTrace_eq_parent_trace (p c : Bool) :
    attachingTrace p c =
      range (ActualPlumbingAttachment.parentInclusion p c ∘
        ActualPlumbingAttachment.attachingMap p) :=
  AdjunctionOffTrace.trace_eq_parent_trace (outerMark c)
    (ActualPlumbingAttachment.attachingMap p)

theorem point_cases (p c : Bool) (q : ActualPlumbingAttachment.Next p c) :
    q ∈ range (childAwayMap p c) ∨ q ∈ range (parentAwayMap p c) ∨ q ∈ attachingTrace p c :=
  AdjunctionOffTrace.point_cases (outerMark c) (ActualPlumbingAttachment.attachingMap p) q

theorem cover (p c : Bool) :
    range (childAwayMap p c) ∪ range (parentAwayMap p c) ∪ attachingTrace p c = univ :=
  AdjunctionOffTrace.cover (outerMark c) (ActualPlumbingAttachment.attachingMap p)

end Poincare4D.ActualAttachmentOffTrace

#print axioms Poincare4D.AdjunctionOffTrace.CellAway
#print axioms Poincare4D.AdjunctionOffTrace.ParentAway
#print axioms Poincare4D.AdjunctionOffTrace.cellAwayMap
#print axioms Poincare4D.AdjunctionOffTrace.parentAwayMap
#print axioms Poincare4D.AdjunctionOffTrace.preimage_image_cellAwayMap
#print axioms Poincare4D.AdjunctionOffTrace.preimage_image_parentAwayMap
#print axioms Poincare4D.AdjunctionOffTrace.injective_cellAwayMap
#print axioms Poincare4D.AdjunctionOffTrace.injective_parentAwayMap
#print axioms Poincare4D.AdjunctionOffTrace.continuous_cellAwayMap
#print axioms Poincare4D.AdjunctionOffTrace.continuous_parentAwayMap
#print axioms Poincare4D.AdjunctionOffTrace.isOpenMap_cellAwayMap
#print axioms Poincare4D.AdjunctionOffTrace.isOpenMap_parentAwayMap
#print axioms Poincare4D.AdjunctionOffTrace.isOpenEmbedding_cellAwayMap
#print axioms Poincare4D.AdjunctionOffTrace.isOpenEmbedding_parentAwayMap
#print axioms Poincare4D.AdjunctionOffTrace.range_cellAwayMap
#print axioms Poincare4D.AdjunctionOffTrace.range_parentAwayMap
#print axioms Poincare4D.AdjunctionOffTrace.trace
#print axioms Poincare4D.AdjunctionOffTrace.trace_eq_parent_trace
#print axioms Poincare4D.AdjunctionOffTrace.point_cases
#print axioms Poincare4D.AdjunctionOffTrace.cover
#print axioms Poincare4D.ActualAttachmentOffTrace.ChildAway
#print axioms Poincare4D.ActualAttachmentOffTrace.ParentAway
#print axioms Poincare4D.ActualAttachmentOffTrace.childAwayMap
#print axioms Poincare4D.ActualAttachmentOffTrace.parentAwayMap
#print axioms Poincare4D.ActualAttachmentOffTrace.childAwayMap_apply
#print axioms Poincare4D.ActualAttachmentOffTrace.parentAwayMap_apply
#print axioms Poincare4D.ActualAttachmentOffTrace.isOpenEmbedding_childAwayMap
#print axioms Poincare4D.ActualAttachmentOffTrace.isOpenEmbedding_parentAwayMap
#print axioms Poincare4D.ActualAttachmentOffTrace.preimage_image_childAwayMap
#print axioms Poincare4D.ActualAttachmentOffTrace.preimage_image_parentAwayMap
#print axioms Poincare4D.ActualAttachmentOffTrace.attachingTrace
#print axioms Poincare4D.ActualAttachmentOffTrace.attachingTrace_eq_parent_trace
#print axioms Poincare4D.ActualAttachmentOffTrace.point_cases
#print axioms Poincare4D.ActualAttachmentOffTrace.cover
