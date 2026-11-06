import NativePipingRelativeArcTransportCore
import NativePipingRelativeArcTransportLiteral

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

theorem exact_raw_native_piping_relative_arc_transport :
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
    let q := planeCoordinates.symm (upper t₀)
      let cap := g '' closedBall (0 : ℂ) R
      γ 0 = p ∧ γ 1 = q ∧ Injective γ ∧ ContDiff ℝ ∞ γ ∧
      (∀ t : ℝ, deriv γ t ≠ 0) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ interior complexLens) ∧
      deriv (pipingUpperHeight ∘ γ) 1 =
        (planeCoordinates (deriv γ 1)).2 - (1-2*t₀)*(planeCoordinates (deriv γ 1)).1 ∧
      0 < deriv (pipingUpperHeight ∘ γ) 1 ∧
      ContMDiff 𝓘(ℝ,ℝ) JFour ∞ (β₁ ∘ γ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ,ℝ) JFour (β₁ ∘ γ) t (1 : ℝ) ≠ 0) ∧
      IsClosedEmbedding (fun t : Icc (0 : ℝ) 1 => β₁ (γ t.val)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ complexLens, β₁ w = β₁ (γ t) → w = γ t) ∧
      β₁ (γ 0) = g y ∧ β₁ (γ 1) = g (D.Δ t₀) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, β₁ (γ t) ∈ cap ↔ t = 0 ∨ t = 1) ∧
      (β₁ ∘ γ) '' Icc (0 : ℝ) 1 ∩ cap = {g y,g (D.Δ t₀)} ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ Obstacles) := by
  change nativePipingRelativeArcTransportLiteral
  exact nativePipingRelativeArcTransportTarget_eq_literal ▸
    nativePipingRelativeArcTransportTarget_holds

end Poincare4D.ActualNativePipingRelativeArcTransport

#print axioms Poincare4D.ActualNativePipingRelativeArcTransport.exact_raw_native_piping_relative_arc_transport
