import NativeWhitneyPhysicalSeamTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology

namespace Poincare4D.ActualNativeWhitneyPhysicalSeam
open ManifoldRelativeImmersion (IPlane JFour)

theorem nativeWhitneyPhysicalSeamTarget_literal :
    nativeWhitneyPhysicalSeamTarget ↔
      ∀ (X : Type) [TopologicalSpace X] [T2Space X]
        [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
        (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour (ℂ × ℂ) X ∞)
        (sheet : Set X) (a b r : ℝ) (J : Set ℝ)
        (γ N : ℝ → ℂ) (θ : ℝ → ℝ) (C M : ℝ × ℝ → ℂ × ℂ),
        a ≤ b → IsOpen J → Icc a b ⊆ J → 0 < r →
        (∀ z ∈ Φ.source, Φ z ∈ sheet ↔ z.2 = 0) →
        (∀ t ∈ Icc a b, (γ t,0) ∈ Φ.source) → InjOn γ (Icc a b) →
        ContDiffOn ℝ ∞ γ J → ContinuousOn N J →
        (∀ t ∈ J, fderiv ℝ γ t (1 : ℝ) ≠ 0 ∧ N t ≠ 0) →
        ContDiffOn ℝ ∞ θ J →
        ContDiffOn ℝ ∞ C (J ×ˢ Ioo (-r) r) → ContDiffOn ℝ ∞ M (J ×ˢ Ioo (-r) r) →
        (∀ t ∈ J, C (t,0) = (γ t,0) ∧ M (t,0) = (γ t,0)) →
        (∀ t ∈ J, (fderiv ℝ C (t,0) (0,1)).2 = N t ∧
          (fderiv ℝ M (t,0) (0,1)).2 = N t) →
        ∃ c d δ : ℝ, c < a ∧ b < d ∧ 0 < δ ∧ δ < r ∧
          let band : Set (ℝ × ℝ) := Ioo c d ×ˢ Ioo (-δ) δ
          let coord : ℝ × ℝ → ℂ × ℂ := fun p => (1 - θ p.1) • C p + θ p.1 • M p
          let B : ℝ × ℝ → X := Φ ∘ coord
          Icc a b ×ˢ ({0} : Set ℝ) ⊆ band ∧ band ⊆ J ×ˢ Ioo (-r) r ∧
          ContMDiffOn 𝓘(ℝ,ℝ × ℝ) JFour ∞ B band ∧
          IsEmbedding (fun p : band => B p.val) ∧
          (∀ p ∈ band, Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) JFour B p)) ∧
          (∀ p ∈ band, coord p ∈ Φ.source ∧ B p ∈ Φ.target ∧ Φ.symm (B p) = coord p) ∧
          (∀ p ∈ band, B p ∈ sheet ↔ p.2 = 0) ∧
          (∀ t ∈ Ioo c d, B (t,0) = Φ (γ t,0) ∧
            (fderiv ℝ (fun p : ℝ × ℝ => Φ.symm (B p)) (t,0) (0,1)).2 = N t) ∧
          (∀ p, θ p.1 = 0 → B p = Φ (C p)) ∧
          (∀ p, θ p.1 = 1 → B p = Φ (M p))
    := Iff.rfl

end Poincare4D.ActualNativeWhitneyPhysicalSeam

#print axioms Poincare4D.ActualNativeWhitneyPhysicalSeam.nativeWhitneyPhysicalSeamTarget_literal
