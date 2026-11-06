import NativeWhitneyUniformSeamEmbeddingTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped ContDiff

namespace Poincare4D.ActualNativeWhitneyUniformSeamEmbedding

theorem nativeWhitneyUniformSeamEmbeddingTarget_literal :
    nativeWhitneyUniformSeamEmbeddingTarget ↔
      ∀ (a b δ : ℝ) (J : Set ℝ) (B : ℝ × ℝ → ℂ × ℂ) (γ : ℝ → ℂ)
        (A : Set (ℂ × ℂ)),
        a ≤ b → 0 < δ → IsOpen J → Icc a b ⊆ J → IsOpen A →
        ContDiffOn ℝ ∞ B (J ×ˢ Ioo (-δ) δ) →
        (∀ t ∈ Icc a b, B (t,0) = (γ t,0)) → InjOn γ (Icc a b) →
        (∀ t ∈ Icc a b, Injective (fderiv ℝ B (t,0))) →
        (∀ t ∈ Icc a b, B (t,0) ∈ A) →
        ∃ c d η : ℝ, c < a ∧ b < d ∧ 0 < η ∧ η < δ ∧
          let band : Set (ℝ × ℝ) := Ioo c d ×ˢ Ioo (-η) η
          Icc a b ×ˢ ({0} : Set ℝ) ⊆ band ∧ band ⊆ J ×ˢ Ioo (-δ) δ ∧
          MapsTo B band A ∧ ContDiffOn ℝ ∞ B band ∧
          (∀ p ∈ band, Injective (fderiv ℝ B p)) ∧
          IsEmbedding (fun p : band => B p.val)
    := Iff.rfl

end Poincare4D.ActualNativeWhitneyUniformSeamEmbedding

#print axioms Poincare4D.ActualNativeWhitneyUniformSeamEmbedding.nativeWhitneyUniformSeamEmbeddingTarget_literal
