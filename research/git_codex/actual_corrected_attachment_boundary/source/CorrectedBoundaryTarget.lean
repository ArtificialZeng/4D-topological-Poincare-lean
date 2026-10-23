import Poincare4D.Freedman.Casson.FiniteCancellation.ExplicitCorrectedAttachment
import Poincare4D.FiniteAttachmentAtlas
import ParentPortBoundary

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualCorrectedAttachmentBoundary
open Set Metric Topology Function DifferentialGeometry.Topology GlobalSelfPlumbing
open CoreFramedTubeBridge
variable {n : ℕ} (sign : Fin n → Bool) (count : Fin n → ℕ)
  (childSign : ∀ k, Fin (count k) → Bool)

abbrev Trace := FiniteKinkMarkedAttachment.Trace count
abbrev Children := FiniteKinkMarkedAttachment.Children childSign

def traceInterior : Set (Trace count) := {a | ‖(a.2.2 : Plane)‖ < normalRadius}
def traceEdge : Set (Trace count) := {a | ‖(a.2.2 : Plane)‖ = normalRadius}
def keptChildren : Set (Children count childSign) :=
  {b | b.2 ∈ FiniteKinkBoundary.boundarySet (childSign b.1)} \
    correctedChildMark childSign '' traceInterior count

def keptParent : Set (FiniteKinkPlumbing.Space sign) :=
  FiniteKinkBoundary.boundarySet sign \
    FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count) '' traceInterior count

/-- Literal retained branch subsets. Equality with a charted manifold boundary
is deliberately not part of this definition or assumed in the target. -/
def retainedBoundary : Set (CorrectedNext sign count childSign) :=
  MarkedAdjunctionBoundary.quotientSet (correctedChildMark childSign)
    (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count))
    (keptChildren count childSign) (keptParent sign count)

/-- All original pieces and parameters; no boundary/atlas certificate input. -/
def correctedAttachmentBoundaryTarget : Prop :=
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

#print axioms correctedAttachmentBoundaryTarget
end Poincare4D.ActualCorrectedAttachmentBoundary
