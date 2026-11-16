import B2SWorkerTargets
import B2SBirthHessian
import B2SBirthIndex

/-! Helper of the H2 B2 programme (`codex/research/git_codex/lead_h2_b2_spike/PROOF_DAG.md`, "Bounded helper candidates"). -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
  {Z : Section10Skeleton.RelTriad U}

theorem wChangesTrans_holds (D : BoundaryData Z) : WChangesTrans D := by
  intro S T R hST hTR
  obtain ⟨K₁, hK₁, hf₁, hV₁⟩ := hST
  obtain ⟨K₂, hK₂, hf₂, hV₂⟩ := hTR
  refine ⟨K₁ ∪ K₂, ⟨hK₁.1.union hK₂.1, Set.union_subset hK₁.2 hK₂.2⟩, ?_, ?_⟩
  · intro x hx
    have hx₁ : x ∉ K₁ := fun h => hx (Or.inl h)
    have hx₂ : x ∉ K₂ := fun h => hx (Or.inr h)
    exact (hf₂ hx₂).trans (hf₁ hx₁)
  · intro x hx
    have hx₁ : x ∉ K₁ := fun h => hx (Or.inl h)
    have hx₂ : x ∉ K₂ := fun h => hx (Or.inr h)
    exact (hV₂ x hx₂).trans (hV₁ x hx₁)

#print axioms wChangesTrans_holds

end Poincare4D.B2S
