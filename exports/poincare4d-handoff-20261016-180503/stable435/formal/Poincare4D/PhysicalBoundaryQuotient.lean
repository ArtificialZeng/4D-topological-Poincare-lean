import Poincare4D.PhysicalBoundaryDefs
import Poincare4D.MarkedAdjunctionBoundary

/-! Full representative and trace identities for the actual retained boundary. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAttachmentBoundary
open Set Metric Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open DifferentialGeometry.Topology

theorem childInclusion_mem_iff (p c : Bool) (b : Space c) :
    ActualPlumbingAttachment.childInclusion p c b ∈ physicalBoundary p c ↔ b ∈ keptChild c :=
  MarkedAdjunctionBoundary.cell_mem_iff (outerMark c) (ActualPlumbingAttachment.attachingMap p)
    (isClosedEmbedding_outerMark c).injective
    (ActualPlumbingAttachment.isClosedEmbedding_attachingMap p).injective
    (keptChild c) (keptParent p) {a | ‖(a.2:Plane)‖=normalRadius}
    (outerMark_mem_keptChild_iff c) (attachMap_mem_keptParent_iff p) b

theorem parentInclusion_mem_iff (p c : Bool) (b : Space p) :
    ActualPlumbingAttachment.parentInclusion p c b ∈ physicalBoundary p c ↔ b ∈ keptParent p :=
  MarkedAdjunctionBoundary.lower_mem_iff (outerMark c) (ActualPlumbingAttachment.attachingMap p)
    (isClosedEmbedding_outerMark c).injective
    (ActualPlumbingAttachment.isClosedEmbedding_attachingMap p).injective
    (keptChild c) (keptParent p) {a | ‖(a.2:Plane)‖=normalRadius}
    (outerMark_mem_keptChild_iff c) (attachMap_mem_keptParent_iff p) b

theorem preimage_physicalBoundary (p c : Bool) :
    adjunctionMk (outerMark c) (ActualPlumbingAttachment.attachingMap p) ⁻¹' physicalBoundary p c =
      Sum.inl '' keptChild c ∪ Sum.inr '' keptParent p :=
  MarkedAdjunctionBoundary.preimage_quotientSet (outerMark c) (ActualPlumbingAttachment.attachingMap p)
    (isClosedEmbedding_outerMark c).injective
    (ActualPlumbingAttachment.isClosedEmbedding_attachingMap p).injective
    (keptChild c) (keptParent p) {a | ‖(a.2:Plane)‖=normalRadius}
    (outerMark_mem_keptChild_iff c) (attachMap_mem_keptParent_iff p)

theorem seam_mem_iff (p c : Bool) (a : OuterTorus) :
    ActualPlumbingAttachment.childInclusion p c (outerMark c a) ∈ physicalBoundary p c ↔
      ‖(a.2:Plane)‖=normalRadius :=
  (childInclusion_mem_iff p c _).trans (outerMark_mem_keptChild_iff c a)

theorem childAway_mem_iff (p c : Bool) (b : ActualAttachmentOffTrace.ChildAway c) :
    ActualAttachmentOffTrace.childAwayMap p c b ∈ physicalBoundary p c ↔ b.val ∈ boundarySet c := by
  change ActualPlumbingAttachment.childInclusion p c b.val ∈ physicalBoundary p c ↔ _
  rw [childInclusion_mem_iff]
  change (b.val ∈ boundarySet c ∧ b.val ∉ removedChild c) ↔ _
  have hn : b.val ∉ removedChild c := fun ⟨a,_,h⟩ => b.2 ⟨a,h⟩
  exact and_iff_left hn

theorem parentAway_mem_iff (p c : Bool) (b : ActualAttachmentOffTrace.ParentAway p) :
    ActualAttachmentOffTrace.parentAwayMap p c b ∈ physicalBoundary p c ↔ b.val ∈ boundarySet p := by
  change ActualPlumbingAttachment.parentInclusion p c b.val ∈ physicalBoundary p c ↔ _
  rw [parentInclusion_mem_iff]
  change (b.val ∈ boundarySet p ∧ b.val ∉ removedParent p) ↔ _
  have hn : b.val ∉ removedParent p := fun ⟨a,_,h⟩ => b.2 ⟨a,h⟩
  exact and_iff_left hn
end Poincare4D.ActualAttachmentBoundary
