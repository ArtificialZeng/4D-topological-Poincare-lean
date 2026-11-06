import NativeWhitneyMiddleTubeChartTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology

namespace Poincare4D.ActualNativeWhitneyMiddleRibbon
open ManifoldRelativeImmersion (IPlane JFour)

/-- An embedded regular band on the actual native tube and unchanged arc. -/
def nativeWhitneyMiddleRibbonTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour (ℂ × ℂ) X ∞)
    (W : Set ℂ) (ρ : ℝ) (sheet : Set X) (γ N : ℝ → ℂ) (l a b u : ℝ),
    0 < ρ → Φ.source = W ×ˢ ball (0 : ℂ) ρ →
    (∀ z ∈ Φ.source, Φ z ∈ sheet ↔ z.2 = 0) →
    l < a → a ≤ b → b < u →
    ContDiffOn ℝ ∞ γ (Ioo l u) → InjOn γ (Ioo l u) →
    (∀ t ∈ Ioo l u, fderiv ℝ γ t (1 : ℝ) ≠ 0) →
    (∀ t ∈ Ioo l u, γ t ∈ W) →
    ContDiffOn ℝ ∞ N (Ioo l u) → (∀ t ∈ Ioo l u, N t ≠ 0) →
    ∃ c d δ : ℝ, c < a ∧ b < d ∧ Icc c d ⊆ Ioo l u ∧ 0 < δ ∧ δ < ρ ∧
      let band : Set (ℝ × ℝ) := Ioo c d ×ˢ Ioo (-δ) δ
      let coord : ℝ × ℝ → ℂ × ℂ := fun p => (γ p.1, p.2 • N p.1)
      let R : ℝ × ℝ → X := Φ ∘ coord
      ContMDiffOn 𝓘(ℝ,ℝ × ℝ) JFour ∞ R band ∧
      IsEmbedding (fun p : band => R p.val) ∧
      (∀ p ∈ band, coord p ∈ Φ.source ∧ R p ∈ Φ.target ∧ Φ.symm (R p) = coord p) ∧
      (∀ t ∈ Ioo c d, R (t,0) = Φ (γ t,0)) ∧
      (∀ p ∈ band, R p ∈ sheet ↔ p.2 = 0) ∧
      (∀ p ∈ band, Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) JFour R p)) ∧
      (∀ t ∈ Ioo c d,
        fderiv ℝ (fun p : ℝ × ℝ => Φ.symm (R p)) (t,0) (0,1) = (0,N t))

end Poincare4D.ActualNativeWhitneyMiddleRibbon
#print axioms Poincare4D.ActualNativeWhitneyMiddleRibbon.nativeWhitneyMiddleRibbonTarget
