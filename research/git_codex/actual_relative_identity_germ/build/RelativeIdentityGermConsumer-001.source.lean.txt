import RelativeIdentityGermTarget
import RelativeIdentityGerm
import DifferentialGeometry.Analysis.Calculus.Interpolation.SmallPerturbation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold NNReal

namespace Poincare4D.ActualRelativeIdentityGerm
open DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem relativeIdentityGermTarget_holds : relativeIdentityGermTarget (E := E) := by
  intro f U A hU h0U hf hf0 hdf0 hA
  exact exists_compact_isotopy_realizing_identity_tangent_germ_fixing hU h0U hf hf0 hdf0 hA

theorem exact_relative_identity_germ_raw :
  ∀ (f : E → E) (U A : Set E), IsOpen U → (0 : E) ∈ U →
    ContDiffOn ℝ ∞ f U → f 0 = 0 →
    HasFDerivAt f (ContinuousLinearMap.id ℝ E) 0 →
    (∀ x ∈ U, x ∈ A → f x = x) →
    ∃ D : ℝ → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞,
      ContDiff ℝ ∞ (fun q : ℝ × E ↦ D q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × E ↦ (D q.1).symm q.2) ∧
      D 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞ ∧
      (D 1 : E → E) =ᶠ[𝓝 0] f ∧ (∀ p, D p 0 = 0) ∧
      (∀ p x, x ∈ A → D p x = x ∧ (D p).symm x = x) ∧
      ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧
        ∀ p x, x ∉ K → D p x = x ∧ (D p).symm x = x := relativeIdentityGermTarget_holds

#print axioms relativeIdentityGermTarget_holds
#print axioms exact_relative_identity_germ_raw
end Poincare4D.ActualRelativeIdentityGerm
