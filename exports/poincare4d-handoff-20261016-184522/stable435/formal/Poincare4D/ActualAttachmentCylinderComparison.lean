import Poincare4D.ActualPlumbingAttachment
import Poincare4D.ChildOuterCollarAbsorption
import DifferentialGeometry.Topology.Attachment.Reparametrization

/-! The actual ordinary attachment is homeomorphic, under the parent and
the marked free end, to attachment through the child's mapping cylinder.
This comparison supplies the geometric input for homotopy gluing; no
homotopy invariance of the resulting double cylinder is assumed here. -/

noncomputable section

set_option synthInstance.maxSize 1024

namespace Poincare4D.ActualAttachmentCylinderComparison

open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing

section Transport

variable {A B B' X : Type*} [TopologicalSpace B] [TopologicalSpace B']
  [TopologicalSpace X]

/-- Transport the cell side of an adjunction by an exactly marked
homeomorphism. The lower side is fixed pointwise. -/
def markedAdjunctionHomeomorph (i : A → B) (j : A → B') (f : A → X)
    (h : B ≃ₜ B') (hmark : ∀ a, h (i a) = j a) :
    AdjunctionSpace i f ≃ₜ AdjunctionSpace j f := by
  have he : h ∘ i = j := funext hmark
  subst j
  exact adjunctionHomeomorphOfCellEquiv i f h

@[simp] theorem markedAdjunctionHomeomorph_cell (i : A → B) (j : A → B')
    (f : A → X) (h : B ≃ₜ B') (hmark : ∀ a, h (i a) = j a) (b : B) :
    markedAdjunctionHomeomorph i j f h hmark (adjunctionCell i f b) =
      adjunctionCell j f (h b) := by
  have he : h ∘ i = j := funext hmark
  subst j
  rfl

@[simp] theorem markedAdjunctionHomeomorph_lower (i : A → B) (j : A → B')
    (f : A → X) (h : B ≃ₜ B') (hmark : ∀ a, h (i a) = j a) (x : X) :
    markedAdjunctionHomeomorph i j f h hmark (adjunctionLower (i := i) f x) =
      adjunctionLower (i := j) f x := by
  have he : h ∘ i = j := funext hmark
  subst j
  rfl

end Transport

def freeEnd (childNegative : Bool) :
    C(OuterTorus, MappingCylinder (ChildOuterCollarAbsorption.outerMap childNegative)) :=
  (mappingCylinderProduct (ChildOuterCollarAbsorption.outerMap childNegative)).comp
    ⟨fun a => (a, 1), continuous_id.prodMk continuous_const⟩

abbrev CylinderNext (parentNegative childNegative : Bool) : Type :=
  AdjunctionSpace (freeEnd childNegative)
    (ActualPlumbingAttachment.attachingMap parentNegative)

instance instTopologicalSpaceCylinderNext (parentNegative childNegative : Bool) :
    TopologicalSpace (CylinderNext parentNegative childNegative) :=
  inferInstanceAs (TopologicalSpace (Quot (adjunctionRel (freeEnd childNegative)
    (ActualPlumbingAttachment.attachingMap parentNegative))))

def comparison (parentNegative childNegative : Bool) :
    CylinderNext parentNegative childNegative ≃ₜ
      ActualPlumbingAttachment.Next parentNegative childNegative :=
  markedAdjunctionHomeomorph (freeEnd childNegative) (outerMark childNegative)
    (ActualPlumbingAttachment.attachingMap parentNegative)
    (ChildOuterCollarAbsorption.absorption childNegative)
    (ChildOuterCollarAbsorption.absorption_free_end childNegative)

theorem comparison_child (parentNegative childNegative : Bool)
    (b : MappingCylinder (ChildOuterCollarAbsorption.outerMap childNegative)) :
    comparison parentNegative childNegative
      (adjunctionCell (freeEnd childNegative)
        (ActualPlumbingAttachment.attachingMap parentNegative) b) =
      ActualPlumbingAttachment.childInclusion parentNegative childNegative
        (ChildOuterCollarAbsorption.absorption childNegative b) :=
  markedAdjunctionHomeomorph_cell _ _ _ _ _ b

theorem comparison_parent (parentNegative childNegative : Bool) (x : Space parentNegative) :
    comparison parentNegative childNegative
      (adjunctionLower (i := freeEnd childNegative)
        (ActualPlumbingAttachment.attachingMap parentNegative) x) =
      ActualPlumbingAttachment.parentInclusion parentNegative childNegative x :=
  markedAdjunctionHomeomorph_lower _ _ _ _ _ x

theorem comparison_free_end (parentNegative childNegative : Bool) (a : OuterTorus) :
    comparison parentNegative childNegative
      (adjunctionCell (freeEnd childNegative)
        (ActualPlumbingAttachment.attachingMap parentNegative) (freeEnd childNegative a)) =
      ActualPlumbingAttachment.childInclusion parentNegative childNegative (outerMark childNegative a) := by
  rw [comparison_child]
  exact congrArg (ActualPlumbingAttachment.childInclusion parentNegative childNegative)
    (ChildOuterCollarAbsorption.absorption_free_end childNegative a)

end Poincare4D.ActualAttachmentCylinderComparison
