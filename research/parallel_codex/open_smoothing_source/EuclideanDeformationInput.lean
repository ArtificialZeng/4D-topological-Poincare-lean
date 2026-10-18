import Poincare4D.BasicTopology
import Mathlib.Topology.CompactOpen

/-! Precise residual input for the Euclidean case of Edwards--Kirby 5.1(1).
This file specifies a missing theorem; it does not prove that input. The
paper's boundary-compatible "proper imbedding" is not `IsProperMap`.
Both the source and target here are boundaryless, so no proper-map condition
is imposed. The topology on the embedding space is the compact-open subtype.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.OpenImmersion
open Set Topology TopologicalSpace
open scoped ContinuousMap

abbrev EmbeddingSpace (U : Opens Euclidean4) :=
  {f : C(U, Euclidean4) // IsEmbedding f}

def inclusionEmbedding (U : Opens Euclidean4) : EmbeddingSpace U :=
  ⟨⟨Subtype.val, continuous_subtype_val⟩, IsEmbedding.subtypeVal⟩

/-- The parameter space really contains the original inclusion. -/
theorem embeddingSpace_nonempty (U : Opens Euclidean4) : Nonempty (EmbeddingSpace U) :=
  ⟨inclusionEmbedding U⟩

/-- A local, continuously chosen deformation of actual embeddings. The output
compact support is a neighbourhood of C in U. This is an explicit unproved
geometric input, not an axiom or an assertion of Edwards--Kirby in Lean. -/
def EuclideanEmbeddingDeformationInput : Prop :=
  ∀ (U : Opens Euclidean4) (C : Set U), IsCompact C →
    ∀ Q : Set (EmbeddingSpace U), IsOpen Q → inclusionEmbedding U ∈ Q →
      ∃ (P : Set (EmbeddingSpace U)), IsOpen P ∧ inclusionEmbedding U ∈ P ∧
        ∃ (K : Set U), IsCompact K ∧ C ⊆ interior K ∧
          ∃ Φ : C(P × unitInterval, EmbeddingSpace U),
            (∀ h : P, Φ (h, 0) = h.val) ∧
            (∀ h : P, ∀ x ∈ C, (Φ (h, 1)).val x = x.val) ∧
            (∀ h : P, ∀ t, Φ (h, t) ∈ Q) ∧
            (∀ h : P, ∀ t, ∀ x ∉ K, (Φ (h, t)).val x = h.val.val x) ∧
            (∀ h : P, h.val = inclusionEmbedding U →
              ∀ t, Φ (h, t) = inclusionEmbedding U)

end Poincare4D.OpenImmersion
