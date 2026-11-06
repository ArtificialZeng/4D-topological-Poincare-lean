import NativeWhitneyPhysicalSeamCore
import NativeWhitneyNormalGermBridgeCore
import NativeWhitneyMiddleRibbonCore
import NativeWhitneyCollarPasteCore
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeWhitneyCompleteEdgeStrip
open ManifoldRelativeImmersion (IPlane JFour)

def edgeBand (a b r : ℝ) : Set (ℝ × ℝ) :=
  Ioo a b ×ˢ Ioo (-r) r

structure EdgeRegularOn {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] (P : ℝ × ℝ → X) (A : ℝ → X)
    (a b r : ℝ) : Prop where
  smooth : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) JFour ∞ P (edgeBand a b r)
  regular : ∀ p ∈ edgeBand a b r,
    Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) JFour P p) ∧ JFour.IsInteriorPoint (P p)
  axis : ∀ t ∈ Ioo a b, P (t,0) = A t

/-- Complete the actual edge in one unchanged tube and the two supplied exact corner reads. -/
def nativeWhitneyCompleteEdgeStripTarget : Prop :=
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
      EqOn P R (edgeBand (b+e/8) t δ)

end Poincare4D.ActualNativeWhitneyCompleteEdgeStrip
#print axioms Poincare4D.ActualNativeWhitneyCompleteEdgeStrip.nativeWhitneyCompleteEdgeStripTarget
