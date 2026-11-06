import NativeWhitneyPipingCompatiblePhysicalTubeTarget
import ManifoldArcWholeMove

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualNativePipingMatchedPhysicalStrip
open ManifoldRelativeImmersion (JFour)
open CleanArcRealization (axis)
open CoreReembedding.ActualArcCassonTransport (startAxis exitAxis)

/-- The whole matched physical strip in the exact original native chart. -/
def nativePipingMatchedPhysicalStripTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (A : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞)
    (βs f₀ f₁ : ℂ → X) (Uβ U₀ U₁ : Set ℂ),
    IsOpen Uβ → IsOpen U₀ → IsOpen U₁ →
    ContMDiffOn 𝓘(ℝ,ℂ) JFour ∞ βs Uβ →
    ContMDiffOn 𝓘(ℝ,ℂ) JFour ∞ f₀ U₀ →
    ContMDiffOn 𝓘(ℝ,ℂ) JFour ∞ f₁ U₁ →
    Complex.ofReal '' Icc (0 : ℝ) 1 ⊆ Uβ →
    (0 : ℂ) ∈ U₀ → (0 : ℂ) ∈ U₁ →
    (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ A.source ∧ A (axis t) = βs (t : ℂ)) →
    (∀ t ∈ Icc (0 : ℝ) 1, Injective (mfderiv 𝓘(ℝ,ℂ) JFour βs (t : ℂ))) →
    f₀ 0 = βs 0 → Injective (mfderiv 𝓘(ℝ,ℂ) JFour f₀ 0) →
    Disjoint (LinearMap.range (mfderiv 𝓘(ℝ,ℂ) JFour βs 0).toLinearMap)
      (LinearMap.range (mfderiv 𝓘(ℝ,ℂ) JFour f₀ 0).toLinearMap) →
    mfderiv 𝓘(ℝ,ℂ) JFour f₁ 0 Complex.I ∉
      LinearMap.range (mfderiv 𝓘(ℝ,ℂ) JFour βs 1).toLinearMap →
    (∀ᶠ u : ℝ in 𝓝 0, f₁ (u : ℂ) = βs (1+(u : ℂ)*Complex.I)) →
    ∃ (L : ℂ ≃L[ℝ] ℂ) (D : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞)
      (δ : ℝ),
      0 < δ ∧ D.target ⊆ A.target ∧
      ((fun z : ℂ => D (z,0)) =ᶠ[𝓝ˢ (Complex.ofReal '' Icc (0 : ℝ) 1)] βs) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ D.source ∧ D (axis t) = βs (t : ℂ) ∧
        βs (t : ℂ) ∈ D.target ∧ D.symm (βs (t : ℂ)) = axis t) ∧
      cthickening δ (axis '' Icc (0 : ℝ) 1) ⊆ D.source ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u : ℝ, ∀ w : ℂ,
        max |u| ‖w‖ ≤ δ → ((⟨t,u⟩ : ℂ),w) ∈ D.source) ∧
      (∀ᶠ w : ℂ in 𝓝 0, startAxis w ∈ D.source ∧ D (startAxis w) = f₀ (L w)) ∧
      (∀ᶠ z : ℂ in 𝓝 0, exitAxis z ∈ D.source ∧ D (exitAxis z) = f₁ z)

end Poincare4D.ActualNativePipingMatchedPhysicalStrip

#print axioms Poincare4D.ActualNativePipingMatchedPhysicalStrip.nativePipingMatchedPhysicalStripTarget
