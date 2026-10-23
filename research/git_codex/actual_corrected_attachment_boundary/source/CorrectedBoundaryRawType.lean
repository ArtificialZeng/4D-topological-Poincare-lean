import CorrectedBoundaryTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualCorrectedAttachmentBoundary
open Set Metric Topology Function DifferentialGeometry.Topology GlobalSelfPlumbing
open CoreFramedTubeBridge
def rawTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k, Fin (count k) → Bool),
    IsClosed (retainedBoundary sign count childSign) ∧
    (adjunctionMk (correctedChildMark childSign)
      (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count)) ⁻¹'
      retainedBoundary sign count childSign =
        Sum.inl '' keptChildren count childSign ∪ Sum.inr '' keptParent sign count) ∧
    (∀ a : Trace count,
      adjunctionCell (correctedChildMark childSign)
        (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count))
        (correctedChildMark childSign a) ∈ retainedBoundary sign count childSign ↔
          ‖(a.2.2 : Plane)‖ = normalRadius)


example : rawTarget = correctedAttachmentBoundaryTarget := rfl
end Poincare4D.ActualCorrectedAttachmentBoundary
