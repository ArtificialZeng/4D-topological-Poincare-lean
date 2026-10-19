import Poincare4D.ActualPlumbingAttachment

/-! The entire retained outer product collar survives the actual child
attachment. Its image still contains an ambient open neighborhood of the
retained marking; this is proved using the full quotient preimage, rather
than only preservation of the marked central points. -/

noncomputable section

namespace Poincare4D.RetainedAttachmentCollar

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing ActualPlumbingAttachment

def collar (parentNegative childNegative : Bool) :
    OuterTorus × I → Next parentNegative childNegative :=
  parentInclusion parentNegative childNegative ∘ GlobalPlumbingCollar.collar parentNegative

theorem isClosedEmbedding_collar (parentNegative childNegative : Bool) :
    IsClosedEmbedding (collar parentNegative childNegative) :=
  (isClosedEmbedding_parentInclusion parentNegative childNegative).comp
    (GlobalPlumbingCollar.isClosedEmbedding_collar parentNegative)

theorem collar_zero (parentNegative childNegative : Bool) (p : OuterTorus) :
    collar parentNegative childNegative (p, 0) = retainedOuterMark parentNegative childNegative p := by
  change parentInclusion parentNegative childNegative (GlobalPlumbingCollar.collar parentNegative (p,0)) = _
  rw [GlobalPlumbingCollar.collar_zero]
  rfl

theorem disjoint_collar_child (parentNegative childNegative : Bool) :
    Disjoint (range (collar parentNegative childNegative))
      (range (childInclusion parentNegative childNegative)) := by
  rw [disjoint_left]
  rintro _ ⟨p,rfl⟩ ⟨q,hq⟩
  obtain ⟨a,_,ha⟩ := (adjunction_cell_eq_lower_iff (outerMark childNegative)
    (attachingMap parentNegative) (isClosedEmbedding_attachingMap parentNegative).injective
      q (GlobalPlumbingCollar.collar parentNegative p)).mp hq
  exact BoundaryTubeMarking.attachMap_avoids_collar parentNegative a ⟨p,ha.symm⟩

def outerNeighborhood (parentNegative childNegative : Bool) : Set (Next parentNegative childNegative) :=
  parentInclusion parentNegative childNegative '' GlobalPlumbingCollar.outerNeighborhood parentNegative

theorem preimage_outerNeighborhood (parentNegative childNegative : Bool) :
    adjunctionMk (outerMark childNegative) (attachingMap parentNegative) ⁻¹'
      outerNeighborhood parentNegative childNegative =
        Sum.inr '' GlobalPlumbingCollar.outerNeighborhood parentNegative := by
  ext p
  cases p with
  | inl q =>
    constructor
    · rintro ⟨x,hx,he⟩
      obtain ⟨a,_,ha⟩ := (adjunction_cell_eq_lower_iff (outerMark childNegative)
        (attachingMap parentNegative) (isClosedEmbedding_attachingMap parentNegative).injective q x).mp he.symm
      have hxcol := GlobalPlumbingCollar.outerNeighborhood_subset_range_collar parentNegative hx
      have hbad : BoundaryTubeMarking.attachMap parentNegative a ∈
          range (GlobalPlumbingCollar.collar parentNegative) := by
        change attachingMap parentNegative a ∈ _
        rw [ha]
        exact hxcol
      exact (BoundaryTubeMarking.attachMap_avoids_collar parentNegative a hbad).elim
    · rintro ⟨_,_,he⟩
      cases he
  | inr x =>
    constructor
    · rintro ⟨y,hy,he⟩
      have hyx := (isClosedEmbedding_parentInclusion parentNegative childNegative).injective he
      exact ⟨x,hyx ▸ hy,rfl⟩
    · rintro ⟨y,hy,he⟩
      cases he
      exact ⟨x,hy,rfl⟩

theorem isOpen_outerNeighborhood (parentNegative childNegative : Bool) :
    IsOpen (outerNeighborhood parentNegative childNegative) := by
  rw [← (isQuotientMap_adjunctionMk (outerMark childNegative)
    (attachingMap parentNegative)).isCoinducing.isOpen_preimage, preimage_outerNeighborhood]
  exact isOpenMap_inr _ (GlobalPlumbingCollar.isOpen_outerNeighborhood parentNegative)

theorem retainedOuterMark_mem_outerNeighborhood (parentNegative childNegative : Bool) (p : OuterTorus) :
    retainedOuterMark parentNegative childNegative p ∈ outerNeighborhood parentNegative childNegative :=
  ⟨outerMark parentNegative p, GlobalPlumbingCollar.outerMark_mem_outerNeighborhood parentNegative p, rfl⟩

theorem outerNeighborhood_subset_range_collar (parentNegative childNegative : Bool) :
    outerNeighborhood parentNegative childNegative ⊆ range (collar parentNegative childNegative) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨p,hp⟩ := GlobalPlumbingCollar.outerNeighborhood_subset_range_collar parentNegative hx
  exact ⟨p, congrArg (parentInclusion parentNegative childNegative) hp⟩

/-- The actual old product collar remains an actual collar after attaching
the child: its whole image contains an open neighborhood of the old mark. -/
theorem retainedOuterMark_subset_interior_range_collar (parentNegative childNegative : Bool) :
    range (retainedOuterMark parentNegative childNegative) ⊆
      interior (range (collar parentNegative childNegative)) := by
  rintro _ ⟨p,rfl⟩
  exact (isOpen_outerNeighborhood parentNegative childNegative).subset_interior_iff.mpr
    (outerNeighborhood_subset_range_collar parentNegative childNegative)
    (retainedOuterMark_mem_outerNeighborhood parentNegative childNegative p)

def collarHomeomorph (parentNegative childNegative : Bool) :
    OuterTorus × I ≃ₜ range (collar parentNegative childNegative) :=
  (isClosedEmbedding_collar parentNegative childNegative).isEmbedding.toHomeomorph

end Poincare4D.RetainedAttachmentCollar
