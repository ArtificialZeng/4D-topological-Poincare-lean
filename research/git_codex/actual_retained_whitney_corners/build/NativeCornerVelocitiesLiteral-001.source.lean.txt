import NativeCornerVelocitiesTarget

noncomputable section
set_option autoImplicit false
open Function
open scoped Manifold ContDiff

namespace Poincare4D.ActualRetainedWhitneyCorners
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel MixedSpace NativeMixedSurjectiveOn)
open ActualImmersionSelfPairs (tangentTransport)

theorem nativeCornerVelocities_exact : nativeCornerVelocitiesTarget ↔
(
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ) (t : ℝ) (h : S (Γ t) = g (Δ t)),
    ContMDiff SphereModel JFour ∞ S → ContMDiff IPlane JFour ∞ g →
    ContMDiff 𝓘(ℝ,ℝ) SphereModel ∞ Γ → ContMDiff 𝓘(ℝ,ℝ) IPlane ∞ Δ →
    NativeMixedSurjectiveOn g S ({(Δ t, Γ t)} : Set MixedSpace) →
    mfderiv 𝓘(ℝ,ℝ) JFour (S ∘ Γ) t (1:ℝ) ≠ 0 →
    mfderiv 𝓘(ℝ,ℝ) JFour (g ∘ Δ) t (1:ℝ) ≠ 0 →
    LinearIndependent ℝ ![
      tangentTransport h (mfderiv 𝓘(ℝ,ℝ) JFour (S ∘ Γ) t (1:ℝ)),
      mfderiv 𝓘(ℝ,ℝ) JFour (g ∘ Δ) t (1:ℝ)]) := Iff.rfl

end Poincare4D.ActualRetainedWhitneyCorners
#print axioms Poincare4D.ActualRetainedWhitneyCorners.nativeCornerVelocities_exact
