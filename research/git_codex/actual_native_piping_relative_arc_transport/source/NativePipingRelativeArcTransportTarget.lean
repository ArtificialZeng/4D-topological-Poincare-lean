import NativeWhitneyPipingCellAvoidanceTarget
import NativeWhitneyPipingTransitionBlocksCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualNativePipingRelativeArcTransport
open WholeWhitneyCollar (upper)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualNativeWhitneyPipingSourceArc (pipingUpperHeight)
open ActualNativeWhitneyPipingCellAvoidance (pipingArcAvoidanceRead)
open DifferentialGeometry.Topology (CellBoundary)

/-- Transport every original physical arc field; no new arc or successful read is assumed. -/
def nativePipingRelativeArcTransportTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (β β₁ : ℂ → X) (p y : ℂ) (t₀ : ℝ) (Obstacles : Set ℂ) (γ : ℝ → ℂ)
    (H : Diffeomorph JFour JFour X X ∞),
    pipingArcAvoidanceRead D β p y t₀ Obstacles γ →
    ContMDiff IPlane JFour ∞ β₁ →
    (∀ z ∈ complexLens, β₁ z = H (β z)) →
    (∀ t ∈ Icc (0 : ℝ) 1, β₁ (γ t) = H (β (γ t))) →
    (∀ z x, x ∈ g '' closedBall (0 : ℂ) R → (β₁ z = x ↔ β z = x)) →
    (∀ z, β z ∈ g '' closedBall (0 : ℂ) R → β₁ =ᶠ[𝓝 z] β) →
    pipingArcAvoidanceRead D β₁ p y t₀ Obstacles γ

end Poincare4D.ActualNativePipingRelativeArcTransport

#print axioms Poincare4D.ActualNativePipingRelativeArcTransport.nativePipingRelativeArcTransportTarget
