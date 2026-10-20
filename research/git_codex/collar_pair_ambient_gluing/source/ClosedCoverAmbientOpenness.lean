import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Constructions

/-!
# Ambient openness detected by a finite closed cover

The two relative-open hypotheses concern actual subspace preimages. Ambient
openness is proved from the closed cover rather than assumed by a collar gluing.
-/

open Set Topology

namespace Poincare4D.CollarPairAmbientGluing

variable {W : Type*} [TopologicalSpace W] {A C S : Set W}

/-- A set is ambient-open if its restrictions to both members of a closed cover
are open. No separation axiom or collar conclusion is assumed. -/
theorem isOpen_of_closed_cover
    (hA : IsClosed A) (hC : IsClosed C) (hcover : A ∪ C = univ)
    (hSA : IsOpen ((Subtype.val : A → W) ⁻¹' S))
    (hSC : IsOpen ((Subtype.val : C → W) ⁻¹' S)) : IsOpen S := by
  have hAc : IsClosed ((Subtype.val : A → W) ''
      (((Subtype.val : A → W) ⁻¹' S)ᶜ)) :=
    hA.isClosedEmbedding_subtypeVal.isClosedMap _ hSA.isClosed_compl
  have hCc : IsClosed ((Subtype.val : C → W) ''
      (((Subtype.val : C → W) ⁻¹' S)ᶜ)) :=
    hC.isClosedEmbedding_subtypeVal.isClosedMap _ hSC.isClosed_compl
  have heq : Sᶜ = ((Subtype.val : A → W) ''
      (((Subtype.val : A → W) ⁻¹' S)ᶜ)) ∪
      ((Subtype.val : C → W) '' (((Subtype.val : C → W) ⁻¹' S)ᶜ)) := by
    ext x
    constructor
    · intro hx
      have hxcover : x ∈ A ∪ C := by rw [hcover]; trivial
      rcases hxcover with hxA | hxC
      · exact Or.inl ⟨⟨x, hxA⟩, hx, rfl⟩
      · exact Or.inr ⟨⟨x, hxC⟩, hx, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact hx
  exact isClosed_compl_iff.mp (heq ▸ hAc.union hCc)

end Poincare4D.CollarPairAmbientGluing
