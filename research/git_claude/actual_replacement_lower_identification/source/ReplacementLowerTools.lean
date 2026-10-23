import DifferentialGeometry.Topology.Manifold.Attachment.AdjunctionInjectivity
import DifferentialGeometry.Topology.Attachment.Basic

/-!
# CL-ACTUAL-REPLACEMENT-LOWER-IDENTIFICATION (X3): generic tool

`isClosedEmbedding_adjunctionLower_of_closed`: the lower map of an adjunction space is a CLOSED EMBEDDING as soon as the
face inclusion `i` is a closed embedding and the attaching map `φ` is continuous.
- Route: direct quotient. For closed `C`, the quotient preimage of `lower '' C` is `C` on the lower summand and
  `i '' (φ⁻¹' C)` on the cell summand (by `adjunctionCell_eq_lower_iff` and `adjunctionLower_injective`). Both are
  closed.
- Neither compactness nor injectivity of `φ` is needed, unlike DG's `isClosedEmbedding_adjunctionLower`, which assumes
  a compact source and injectivity of both maps.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.ActualReplacementLowerTools
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold.Attachment (adjunctionLower_injective adjunctionCell_eq_lower_iff)

/-- **The lower map of an adjunction space is a closed embedding** when the face inclusion is a closed embedding and
the attaching map is continuous. -/
theorem isClosedEmbedding_adjunctionLower_of_closed {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] (i : A → B) (φ : A → X) (hi : IsClosedEmbedding i) (hφ : Continuous φ) :
    IsClosedEmbedding (adjunctionLower (i := i) φ) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (continuous_adjunctionLower i φ)
    (adjunctionLower_injective i φ hi.injective) ?_
  intro C hC
  rw [← (isQuotientMap_adjunctionMk i φ).isCoinducing.isClosed_preimage, isClosed_sum_iff]
  have h1 : Sum.inl ⁻¹' (adjunctionMk i φ ⁻¹' (adjunctionLower (i := i) φ '' C)) = i '' (φ ⁻¹' C) := by
    ext b
    constructor
    · rintro ⟨c, hc, he⟩
      obtain ⟨a, ha, hφa⟩ := (adjunctionCell_eq_lower_iff i φ hi.injective b c).1 he.symm
      exact ⟨a, by rw [mem_preimage, hφa]; exact hc, ha⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨φ a, ha, (adjunction_coherence i φ a).symm⟩
  have h2 : Sum.inr ⁻¹' (adjunctionMk i φ ⁻¹' (adjunctionLower (i := i) φ '' C)) = C := by
    ext x
    constructor
    · rintro ⟨c, hc, he⟩
      rw [← adjunctionLower_injective i φ hi.injective he]
      exact hc
    · intro hx
      exact ⟨x, hx, rfl⟩
  rw [h1, h2]
  exact ⟨hi.isClosedMap _ (hC.preimage hφ), hC⟩

end Poincare4D.ActualReplacementLowerTools
