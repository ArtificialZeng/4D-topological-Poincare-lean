import Poincare4D.ActualCollarCoordinates
import Poincare4D.OpenAdjunctionCoordinates

/-! A genuine open neighborhood of the entire actual attaching solid torus
is an ordinary adjunction of its actual child and parent collar coordinates.
The inverse and openness follow from proved full-quotient-preimage formulas. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualAttachmentEdge

open Set Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing

abbrev CollarAdjunction (parentNegative : Bool) :=
  AdjunctionSpace childMark (parentMark parentNegative)

def inclusion (parentNegative childNegative : Bool) :
    CollarAdjunction parentNegative → ActualPlumbingAttachment.Next parentNegative childNegative :=
  OpenAdjunctionCoordinates.map (outerMark childNegative)
    (ActualPlumbingAttachment.attachingMap parentNegative) childMark (parentMark parentNegative)
    (childCoordinates childNegative) (parentCoordinates parentNegative)
    (childCoordinates_mark childNegative) (parentCoordinates_mark parentNegative)

theorem inclusion_child (parentNegative childNegative : Bool) (p : ChildSource) :
    inclusion parentNegative childNegative
      (adjunctionCell childMark (parentMark parentNegative) p) =
        ActualPlumbingAttachment.childInclusion parentNegative childNegative
          (childCoordinates childNegative p) := rfl

theorem inclusion_parent (parentNegative childNegative : Bool) (p : ParentSource parentNegative) :
    inclusion parentNegative childNegative
      (adjunctionLower (i := childMark) (parentMark parentNegative) p) =
        ActualPlumbingAttachment.parentInclusion parentNegative childNegative
          (parentCoordinates parentNegative p) := rfl

theorem isOpenEmbedding_inclusion (parentNegative childNegative : Bool) :
    IsOpenEmbedding (inclusion parentNegative childNegative) :=
  OpenAdjunctionCoordinates.isOpenEmbedding_map (outerMark childNegative)
    (ActualPlumbingAttachment.attachingMap parentNegative) childMark (parentMark parentNegative)
    (childCoordinates childNegative) (parentCoordinates parentNegative)
    (isOpenEmbedding_childCoordinates childNegative) (isOpenEmbedding_parentCoordinates parentNegative)
    (childCoordinates_mark childNegative) (parentCoordinates_mark parentNegative)
    (isClosedEmbedding_outerMark childNegative).injective
    (ActualPlumbingAttachment.isClosedEmbedding_attachingMap parentNegative).injective

def neighborhood (parentNegative childNegative : Bool) :
    Set (ActualPlumbingAttachment.Next parentNegative childNegative) :=
  range (inclusion parentNegative childNegative)

theorem isOpen_neighborhood (parentNegative childNegative : Bool) :
    IsOpen (neighborhood parentNegative childNegative) :=
  (isOpenEmbedding_inclusion parentNegative childNegative).isOpen_range

def neighborhoodHomeomorph (parentNegative childNegative : Bool) :
    CollarAdjunction parentNegative ≃ₜ neighborhood parentNegative childNegative :=
  (isOpenEmbedding_inclusion parentNegative childNegative).isEmbedding.toHomeomorph

theorem neighborhood_eq_union (parentNegative childNegative : Bool) :
    neighborhood parentNegative childNegative =
      ActualPlumbingAttachment.childInclusion parentNegative childNegative ''
        range (childCoordinates childNegative) ∪
      ActualPlumbingAttachment.parentInclusion parentNegative childNegative ''
        range (parentCoordinates parentNegative) := by
  ext q
  constructor
  · rintro ⟨x,rfl⟩
    induction x using Quot.ind with
    | mk x =>
      cases x with
      | inl x => exact Or.inl ⟨_,⟨x,rfl⟩,rfl⟩
      | inr x => exact Or.inr ⟨_,⟨x,rfl⟩,rfl⟩
  · rintro (⟨x,⟨p,rfl⟩,rfl⟩ | ⟨x,⟨p,rfl⟩,rfl⟩)
    · exact ⟨adjunctionCell childMark (parentMark parentNegative) p,rfl⟩
    · exact ⟨adjunctionLower (i := childMark) (parentMark parentNegative) p,rfl⟩

/-- The complete preimage in both actual summands. In particular the open
image is proved saturated, including every attaching-edge representative. -/
theorem preimage_neighborhood (parentNegative childNegative : Bool) :
    adjunctionMk (outerMark childNegative) (ActualPlumbingAttachment.attachingMap parentNegative) ⁻¹'
      neighborhood parentNegative childNegative =
        Sum.inl '' range (childCoordinates childNegative) ∪
        Sum.inr '' range (parentCoordinates parentNegative) := by
  have h := OpenAdjunctionCoordinates.preimage_image (outerMark childNegative)
    (ActualPlumbingAttachment.attachingMap parentNegative) childMark (parentMark parentNegative)
    (childCoordinates childNegative) (parentCoordinates parentNegative)
    (isOpenEmbedding_childCoordinates childNegative) (isOpenEmbedding_parentCoordinates parentNegative)
    (childCoordinates_mark childNegative) (parentCoordinates_mark parentNegative)
    (isClosedEmbedding_outerMark childNegative).injective
    (ActualPlumbingAttachment.isClosedEmbedding_attachingMap parentNegative).injective univ
  rw [image_univ] at h
  change adjunctionMk (outerMark childNegative) (ActualPlumbingAttachment.attachingMap parentNegative) ⁻¹'
    range (inclusion parentNegative childNegative) = _ at h
  rw [neighborhood,h]
  ext q
  constructor
  · rintro ⟨x,_,rfl⟩
    cases x with
    | inl x => exact Or.inl ⟨_,⟨x,rfl⟩,rfl⟩
    | inr x => exact Or.inr ⟨_,⟨x,rfl⟩,rfl⟩
  · rintro (⟨_,⟨x,rfl⟩,rfl⟩|⟨_,⟨x,rfl⟩,rfl⟩)
    · exact ⟨Sum.inl x,mem_univ _,rfl⟩
    · exact ⟨Sum.inr x,mem_univ _,rfl⟩

theorem attaching_mem_neighborhood (parentNegative childNegative : Bool) (a : OuterTorus) :
    ActualPlumbingAttachment.childInclusion parentNegative childNegative (outerMark childNegative a) ∈
      neighborhood parentNegative childNegative := by
  refine ⟨adjunctionCell childMark (parentMark parentNegative) (childMark a),?_⟩
  rw [inclusion_child,childCoordinates_mark]

end Poincare4D.ActualAttachmentEdge
