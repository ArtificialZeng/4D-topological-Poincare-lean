import NativeWhitneyCompleteEdgeStripTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeWhitneyCompleteEdgeJet
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyCompleteEdgeStrip (edgeBand EdgeRegularOn)

/-- Retain the actual central normal field and tube read in the complete edge construction. -/
def nativeWhitneyCompleteEdgeJetTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour (ℂ × ℂ) X ∞)
    (W : Set ℂ) (ρ : ℝ) (sheet : Set X)
    (A : ℝ → X) (γ N₀ N₁ : ℝ → ℂ)
    (C₀ C₁ : ℝ × ℝ → ℂ × ℂ) (L R : ℝ × ℝ → X)
    (s t l u a b e r : ℝ),
    0 < ρ → 0 < e → 0 < r →
    s < a-e → a+2*e < b-2*e → b+e < t → l < a-e → b+e < u →
    Φ.source = W ×ˢ ball (0 : ℂ) ρ →
    (∀ z ∈ Φ.source, Φ z ∈ sheet ↔ z.2 = 0) →
    ContDiffOn ℝ ∞ γ (Ioo l u) → InjOn γ (Ioo l u) →
    (∀ v ∈ Ioo l u, γ v ∈ W ∧ fderiv ℝ γ v (1 : ℝ) ≠ 0 ∧ Φ (γ v,0) = A v) →
    ContDiffOn ℝ ∞ N₀ (ball a e) → ContDiffOn ℝ ∞ N₁ (ball b e) →
    (∀ v ∈ ball a e, N₀ v ≠ 0) → (∀ v ∈ ball b e, N₁ v ≠ 0) →
    ContDiffOn ℝ ∞ C₀ (edgeBand (a-e) (a+e) r) →
    ContDiffOn ℝ ∞ C₁ (edgeBand (b-e) (b+e) r) →
    (∀ v ∈ Ioo (a-e) (a+e), C₀ (v,0) = (γ v,0) ∧
      (fderiv ℝ C₀ (v,0) (0,1)).2 = N₀ v) →
    (∀ v ∈ Ioo (b-e) (b+e), C₁ (v,0) = (γ v,0) ∧
      (fderiv ℝ C₁ (v,0) (0,1)).2 = N₁ v) →
    EqOn (Φ ∘ C₀) L (edgeBand (a-e) (a+e) r) →
    EqOn (Φ ∘ C₁) R (edgeBand (b-e) (b+e) r) →
    EdgeRegularOn L A s (a-e/8) r → EdgeRegularOn R A (b+e/8) t r →
    ∃ (δ : ℝ) (P : ℝ × ℝ → X), 0 < δ ∧ δ < r ∧
      EdgeRegularOn P A s t δ ∧
      EqOn P L (edgeBand s (a-e/8) δ) ∧
      EqOn P R (edgeBand (b+e/8) t δ) ∧
      ∃ N : ℝ → ℂ, ContDiff ℝ ∞ N ∧ (∀ v, N v ≠ 0) ∧
        EqOn N N₀ (ball a (e/2)) ∧ EqOn N N₁ (ball b (e/2)) ∧
        (∀ p ∈ edgeBand (a-e/4) (b+e/4) δ,
          P p ∈ Φ.target ∧ (P p ∈ sheet ↔ p.2 = 0)) ∧
        (∀ v ∈ Ioo (a-e/4) (b+e/4),
          Φ.symm (P (v,0)) = (γ v,0) ∧
          (fderiv ℝ (fun p : ℝ × ℝ => Φ.symm (P p)) (v,0) (0,1)).2 = N v)

end Poincare4D.ActualNativeWhitneyCompleteEdgeJet
#print axioms Poincare4D.ActualNativeWhitneyCompleteEdgeJet.nativeWhitneyCompleteEdgeJetTarget
