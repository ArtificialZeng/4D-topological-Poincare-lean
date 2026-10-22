import RelativeSmallGermCutoff
import DifferentialGeometry.Analysis.Calculus.Interpolation.SmallPerturbation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold NNReal

namespace Poincare4D.ActualRelativeIdentityGerm
open DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def relativeIdentityGermTarget : Prop :=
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
        ∀ p x, x ∉ K → D p x = x ∧ (D p).symm x = x

end Poincare4D.ActualRelativeIdentityGerm
