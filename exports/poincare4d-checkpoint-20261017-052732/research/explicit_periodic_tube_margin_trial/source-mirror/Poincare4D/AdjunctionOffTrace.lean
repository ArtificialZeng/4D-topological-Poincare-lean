import DifferentialGeometry.Topology.Attachment.Basic
import DifferentialGeometry.Topology.Manifold.Attachment.AdjunctionInjectivity

/-! Actual open embeddings away from the trace of an ordinary adjunction.
The arbitrary-subset inverse-image equations check the complete disjoint-sum
quotient preimage; openness is proved from that actual quotient topology. -/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.AdjunctionOffTrace

open Set Topology Function
open DifferentialGeometry.Topology

universe uA uB uX

variable {A : Type uA} {B : Type uB} {X : Type uX}

abbrev CellAway (i : A → B) := (range i)ᶜ
abbrev ParentAway (f : A → X) := (range f)ᶜ

def cellAwayMap (i : A → B) (f : A → X) : CellAway i → AdjunctionSpace i f :=
  adjunctionCell i f ∘ Subtype.val

def parentAwayMap (i : A → B) (f : A → X) : ParentAway f → AdjunctionSpace i f :=
  adjunctionLower (i := i) f ∘ Subtype.val

/-- The full quotient preimage has no parent representatives, for every
subset of the child-away domain, without any openness assumption on S. -/
theorem preimage_image_cellAwayMap (i : A → B) (f : A → X) (hf : Injective f)
    (S : Set (CellAway i)) :
    adjunctionMk i f ⁻¹' (cellAwayMap i f '' S) =
      Sum.inl '' (Subtype.val '' S) := by
  ext z
  constructor
  · rintro ⟨p, hp, he⟩
    cases z with
    | inl b =>
      have hpb : p.val = b := Manifold.Attachment.adjunctionCell_injective i f hf he
      exact ⟨p.val, ⟨p, hp, rfl⟩, congrArg Sum.inl hpb⟩
    | inr x =>
      obtain ⟨a, ha, _⟩ := (adjunction_cell_eq_lower_iff i f hf p.val x).mp he
      exact (p.property ⟨a, ha⟩).elim
  · rintro ⟨b, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩

/-- The symmetric full preimage equation excludes every child representative. -/
theorem preimage_image_parentAwayMap (i : A → B) (f : A → X) (hi : Injective i)
    (S : Set (ParentAway f)) :
    adjunctionMk i f ⁻¹' (parentAwayMap i f '' S) =
      Sum.inr '' (Subtype.val '' S) := by
  ext z
  constructor
  · rintro ⟨p, hp, he⟩
    cases z with
    | inl b =>
      obtain ⟨a, _, ha⟩ :=
        (Manifold.Attachment.adjunctionCell_eq_lower_iff i f hi b p.val).mp he.symm
      exact (p.property ⟨a, ha⟩).elim
    | inr x =>
      have hpx : p.val = x := Manifold.Attachment.adjunctionLower_injective i f hi he
      exact ⟨p.val, ⟨p, hp, rfl⟩, congrArg Sum.inr hpx⟩
  · rintro ⟨x, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩

theorem injective_cellAwayMap (i : A → B) (f : A → X) (hf : Injective f) :
    Injective (cellAwayMap i f) :=
  (Manifold.Attachment.adjunctionCell_injective i f hf).comp Subtype.val_injective

theorem injective_parentAwayMap (i : A → B) (f : A → X) (hi : Injective i) :
    Injective (parentAwayMap i f) :=
  (Manifold.Attachment.adjunctionLower_injective i f hi).comp Subtype.val_injective

section Topological

variable [TopologicalSpace B] [TopologicalSpace X]

theorem continuous_cellAwayMap (i : A → B) (f : A → X) : Continuous (cellAwayMap i f) :=
  (continuous_adjunctionCell i f).comp continuous_subtype_val

theorem continuous_parentAwayMap (i : A → B) (f : A → X) : Continuous (parentAwayMap i f) :=
  (continuous_adjunctionLower i f).comp continuous_subtype_val

theorem isOpenMap_cellAwayMap (i : A → B) (f : A → X)
    (hf : Injective f) (hiClosed : IsClosed (range i)) : IsOpenMap (cellAwayMap i f) := by
  intro S hS
  apply (isQuotientMap_adjunctionMk i f).isCoinducing.isOpen_preimage.mp
  rw [preimage_image_cellAwayMap i f hf]
  exact isOpenMap_inl _ (hiClosed.isOpen_compl.isOpenMap_subtype_val S hS)

theorem isOpenMap_parentAwayMap (i : A → B) (f : A → X)
    (hi : Injective i) (hfClosed : IsClosed (range f)) : IsOpenMap (parentAwayMap i f) := by
  intro S hS
  apply (isQuotientMap_adjunctionMk i f).isCoinducing.isOpen_preimage.mp
  rw [preimage_image_parentAwayMap i f hi]
  exact isOpenMap_inr _ (hfClosed.isOpen_compl.isOpenMap_subtype_val S hS)

/-- A genuine open embedding from the child complement of the attaching trace. -/
theorem isOpenEmbedding_cellAwayMap (i : A → B) (f : A → X)
    (hf : Injective f) (hiClosed : IsClosed (range i)) : IsOpenEmbedding (cellAwayMap i f) :=
  .of_continuous_injective_isOpenMap (continuous_cellAwayMap i f)
    (injective_cellAwayMap i f hf) (isOpenMap_cellAwayMap i f hf hiClosed)

/-- A genuine open embedding from the parent complement of the attaching trace. -/
theorem isOpenEmbedding_parentAwayMap (i : A → B) (f : A → X)
    (hi : Injective i) (hfClosed : IsClosed (range f)) : IsOpenEmbedding (parentAwayMap i f) :=
  .of_continuous_injective_isOpenMap (continuous_parentAwayMap i f)
    (injective_parentAwayMap i f hi) (isOpenMap_parentAwayMap i f hi hfClosed)

end Topological

theorem range_cellAwayMap (i : A → B) (f : A → X) :
    range (cellAwayMap i f) = adjunctionCell i f '' (range i)ᶜ := by
  rw [cellAwayMap, range_comp, Subtype.range_coe]

theorem range_parentAwayMap (i : A → B) (f : A → X) :
    range (parentAwayMap i f) = adjunctionLower (i := i) f '' (range f)ᶜ := by
  rw [parentAwayMap, range_comp, Subtype.range_coe]

def trace (i : A → B) (f : A → X) : Set (AdjunctionSpace i f) :=
  range (adjunctionCell i f ∘ i)

theorem trace_eq_parent_trace (i : A → B) (f : A → X) :
    trace i f = range (adjunctionLower (i := i) f ∘ f) := by
  unfold trace
  congr 1
  exact funext (adjunction_coherence i f)

/-- Exhaustion of the actual ordinary adjunction, requiring neither
injectivity nor any topological hypothesis on the attaching domain. -/
theorem point_cases (i : A → B) (f : A → X) (q : AdjunctionSpace i f) :
    q ∈ range (cellAwayMap i f) ∨ q ∈ range (parentAwayMap i f) ∨ q ∈ trace i f := by
  classical
  induction q using Quot.ind with
  | mk z =>
    cases z with
    | inl b =>
      by_cases hb : b ∈ range i
      · obtain ⟨a, rfl⟩ := hb
        exact Or.inr (Or.inr ⟨a, rfl⟩)
      · exact Or.inl ⟨⟨b, hb⟩, rfl⟩
    | inr x =>
      by_cases hx : x ∈ range f
      · obtain ⟨a, rfl⟩ := hx
        exact Or.inr (Or.inr ⟨a, adjunction_coherence i f a⟩)
      · exact Or.inr (Or.inl ⟨⟨x, hx⟩, rfl⟩)

theorem cover (i : A → B) (f : A → X) :
    range (cellAwayMap i f) ∪ range (parentAwayMap i f) ∪ trace i f = univ := by
  apply eq_univ_of_forall
  intro q
  rcases point_cases i f q with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

end Poincare4D.AdjunctionOffTrace
