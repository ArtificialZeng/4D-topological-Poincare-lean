import Poincare4D.AdjunctionOffTrace

/-! Explicit compatible marked sets descend through an actual ordinary
adjunction. These statements concern literal subsets and the quotient
topology; no boundary, atlas, manifold, or compactness structure is input. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.MarkedAdjunctionBoundary

open Set Function Topology
open DifferentialGeometry.Topology

universe uA uB uX

variable {A : Type uA} {B : Type uB} {X : Type uX}

def quotientSet (i : A → B) (f : A → X) (BC : Set B) (BX : Set X) :
    Set (AdjunctionSpace i f) :=
  adjunctionCell i f '' BC ∪ adjunctionLower (i := i) f '' BX

theorem quotientSet_eq_image_sum (i : A → B) (f : A → X) (BC : Set B) (BX : Set X) :
    quotientSet i f BC BX = adjunctionMk i f '' (Sum.inl '' BC ∪ Sum.inr '' BX) := by
  rw [image_union, image_image, image_image]
  rfl

theorem cell_mem_iff (i : A → B) (f : A → X) (hi : Injective i) (hf : Injective f)
    (BC : Set B) (BX : Set X) (K : Set A)
    (hC : ∀ a, i a ∈ BC ↔ a ∈ K) (hX : ∀ a, f a ∈ BX ↔ a ∈ K) (b : B) :
    adjunctionCell i f b ∈ quotientSet i f BC BX ↔ b ∈ BC := by
  constructor
  · rintro (⟨b', hb', he⟩ | ⟨x, hx, he⟩)
    · exact (Manifold.Attachment.adjunctionCell_injective i f hf he) ▸ hb'
    · obtain ⟨a, ha, hfa⟩ :=
        (Manifold.Attachment.adjunctionCell_eq_lower_iff i f hi b x).mp he.symm
      have hK : a ∈ K := (hX a).mp (hfa.symm ▸ hx)
      exact ha ▸ (hC a).mpr hK
  · intro hb
    exact Or.inl ⟨b, hb, rfl⟩

theorem lower_mem_iff (i : A → B) (f : A → X) (hi : Injective i) (hf : Injective f)
    (BC : Set B) (BX : Set X) (K : Set A)
    (hC : ∀ a, i a ∈ BC ↔ a ∈ K) (hX : ∀ a, f a ∈ BX ↔ a ∈ K) (x : X) :
    adjunctionLower (i := i) f x ∈ quotientSet i f BC BX ↔ x ∈ BX := by
  constructor
  · rintro (⟨b, hb, he⟩ | ⟨x', hx', he⟩)
    · obtain ⟨a, ha, hfa⟩ :=
        (adjunction_cell_eq_lower_iff i f hf b x).mp he
      have hK : a ∈ K := (hC a).mp (ha.symm ▸ hb)
      exact hfa ▸ (hX a).mpr hK
    · exact (Manifold.Attachment.adjunctionLower_injective i f hi he) ▸ hx'
  · intro hx
    exact Or.inr ⟨x, hx, rfl⟩

theorem preimage_cell (i : A → B) (f : A → X) (hi : Injective i) (hf : Injective f)
    (BC : Set B) (BX : Set X) (K : Set A)
    (hC : ∀ a, i a ∈ BC ↔ a ∈ K) (hX : ∀ a, f a ∈ BX ↔ a ∈ K) :
    adjunctionCell i f ⁻¹' quotientSet i f BC BX = BC := by
  ext b
  exact cell_mem_iff i f hi hf BC BX K hC hX b

theorem preimage_lower (i : A → B) (f : A → X) (hi : Injective i) (hf : Injective f)
    (BC : Set B) (BX : Set X) (K : Set A)
    (hC : ∀ a, i a ∈ BC ↔ a ∈ K) (hX : ∀ a, f a ∈ BX ↔ a ∈ K) :
    adjunctionLower (i := i) f ⁻¹' quotientSet i f BC BX = BX := by
  ext x
  exact lower_mem_iff i f hi hf BC BX K hC hX x

/-- The full disjoint-sum preimage includes every representative and no
additional representatives transported across the attaching trace. -/
theorem preimage_quotientSet (i : A → B) (f : A → X) (hi : Injective i) (hf : Injective f)
    (BC : Set B) (BX : Set X) (K : Set A)
    (hC : ∀ a, i a ∈ BC ↔ a ∈ K) (hX : ∀ a, f a ∈ BX ↔ a ∈ K) :
    adjunctionMk i f ⁻¹' quotientSet i f BC BX = Sum.inl '' BC ∪ Sum.inr '' BX := by
  ext z
  cases z with
  | inl b =>
    change adjunctionCell i f b ∈ quotientSet i f BC BX ↔ _
    simpa using cell_mem_iff i f hi hf BC BX K hC hX b
  | inr x =>
    change adjunctionLower (i := i) f x ∈ quotientSet i f BC BX ↔ _
    simpa using lower_mem_iff i f hi hf BC BX K hC hX x

theorem seam_cell_mem_iff (i : A → B) (f : A → X) (hi : Injective i) (hf : Injective f)
    (BC : Set B) (BX : Set X) (K : Set A)
    (hC : ∀ a, i a ∈ BC ↔ a ∈ K) (hX : ∀ a, f a ∈ BX ↔ a ∈ K) (a : A) :
    adjunctionCell i f (i a) ∈ quotientSet i f BC BX ↔ a ∈ K :=
  (cell_mem_iff i f hi hf BC BX K hC hX (i a)).trans (hC a)

theorem seam_lower_mem_iff (i : A → B) (f : A → X) (hi : Injective i) (hf : Injective f)
    (BC : Set B) (BX : Set X) (K : Set A)
    (hC : ∀ a, i a ∈ BC ↔ a ∈ K) (hX : ∀ a, f a ∈ BX ↔ a ∈ K) (a : A) :
    adjunctionLower (i := i) f (f a) ∈ quotientSet i f BC BX ↔ a ∈ K :=
  (lower_mem_iff i f hi hf BC BX K hC hX (f a)).trans (hX a)

theorem seam_image_eq (i : A → B) (f : A → X) (K : Set A) :
    (adjunctionCell i f ∘ i) '' K = (adjunctionLower (i := i) f ∘ f) '' K := by
  congr 1
  exact funext (adjunction_coherence i f)

theorem quotientSet_inter_trace (i : A → B) (f : A → X) (hi : Injective i) (hf : Injective f)
    (BC : Set B) (BX : Set X) (K : Set A)
    (hC : ∀ a, i a ∈ BC ↔ a ∈ K) (hX : ∀ a, f a ∈ BX ↔ a ∈ K) :
    quotientSet i f BC BX ∩ range (adjunctionCell i f ∘ i) =
      (adjunctionCell i f ∘ i) '' K := by
  ext q
  constructor
  · rintro ⟨hq, a, rfl⟩
    exact ⟨a, (seam_cell_mem_iff i f hi hf BC BX K hC hX a).mp hq, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(seam_cell_mem_iff i f hi hf BC BX K hC hX a).mpr ha, ⟨a, rfl⟩⟩

section Topological

variable [TopologicalSpace B] [TopologicalSpace X]

theorem isClosed_quotientSet (i : A → B) (f : A → X) (hi : Injective i) (hf : Injective f)
    (BC : Set B) (BX : Set X) (K : Set A)
    (hC : ∀ a, i a ∈ BC ↔ a ∈ K) (hX : ∀ a, f a ∈ BX ↔ a ∈ K)
    (hBC : IsClosed BC) (hBX : IsClosed BX) : IsClosed (quotientSet i f BC BX) := by
  apply (isQuotientMap_adjunctionMk i f).isCoinducing.isClosed_preimage.mp
  rw [preimage_quotientSet i f hi hf BC BX K hC hX]
  exact (IsClosedEmbedding.inl.isClosedMap _ hBC).union
    (IsClosedEmbedding.inr.isClosedMap _ hBX)

theorem isClosed_quotientSet_iff (i : A → B) (f : A → X) (hi : Injective i) (hf : Injective f)
    (BC : Set B) (BX : Set X) (K : Set A)
    (hC : ∀ a, i a ∈ BC ↔ a ∈ K) (hX : ∀ a, f a ∈ BX ↔ a ∈ K) :
    IsClosed (quotientSet i f BC BX) ↔ IsClosed BC ∧ IsClosed BX := by
  constructor
  · intro h
    constructor
    · rw [← preimage_cell i f hi hf BC BX K hC hX]
      exact h.preimage (continuous_adjunctionCell i f)
    · rw [← preimage_lower i f hi hf BC BX K hC hX]
      exact h.preimage (continuous_adjunctionLower i f)
  · rintro ⟨hBC, hBX⟩
    exact isClosed_quotientSet i f hi hf BC BX K hC hX hBC hBX

end Topological

end Poincare4D.MarkedAdjunctionBoundary

#print axioms Poincare4D.MarkedAdjunctionBoundary.quotientSet
#print axioms Poincare4D.MarkedAdjunctionBoundary.quotientSet_eq_image_sum
#print axioms Poincare4D.MarkedAdjunctionBoundary.cell_mem_iff
#print axioms Poincare4D.MarkedAdjunctionBoundary.lower_mem_iff
#print axioms Poincare4D.MarkedAdjunctionBoundary.preimage_cell
#print axioms Poincare4D.MarkedAdjunctionBoundary.preimage_lower
#print axioms Poincare4D.MarkedAdjunctionBoundary.preimage_quotientSet
#print axioms Poincare4D.MarkedAdjunctionBoundary.seam_cell_mem_iff
#print axioms Poincare4D.MarkedAdjunctionBoundary.seam_lower_mem_iff
#print axioms Poincare4D.MarkedAdjunctionBoundary.seam_image_eq
#print axioms Poincare4D.MarkedAdjunctionBoundary.quotientSet_inter_trace
#print axioms Poincare4D.MarkedAdjunctionBoundary.isClosed_quotientSet
#print axioms Poincare4D.MarkedAdjunctionBoundary.isClosed_quotientSet_iff
