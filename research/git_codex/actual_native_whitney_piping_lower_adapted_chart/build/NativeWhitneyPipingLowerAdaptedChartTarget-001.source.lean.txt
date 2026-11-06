import NativeWhitneyPipingUpperAdaptedChartTarget
import IsolatedMixedPlumbingTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyPipingLowerAdaptedChart
open ManifoldRelativeImmersion (IPlane JFour)
open ActualImmersionSelfPairs (tangentTransport)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualOriginalIsolatedMixedPlumbing (IsolatedMixedPlumbing)
open ActualNativeWhitneyPipingUpperAdaptedChart
  (PipingModel PipingParameters pipingEndpointBox)

/-- The same actual interior cap pair and selected physical arc have an
isolated lower endpoint chart recognizing both whole original sheets. -/
def nativeWhitneyPipingLowerAdaptedChartTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β g : ℂ → X) (R : ℝ) (γ : ℝ → ℂ) (p y : ℂ) (h : g y = β p),
    ContMDiff IPlane JFour ∞ β → ContMDiff IPlane JFour ∞ g →
    γ 0 = p → ContDiff ℝ ∞ γ → deriv γ 0 ≠ 0 →
    p ∈ interior complexLens → y ∈ ball (0 : ℂ) R → JFour.IsInteriorPoint (β p) →
    IsCompl (mfderiv IPlane JFour β p).range
      (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).range) →
    (∀ x ∈ complexLens, β x = β p → x = p) →
    (∀ z ∈ closedBall (0 : ℂ) R, g z = g y → z = y) →
    let cap := g '' closedBall (0 : ℂ) R
    let disk := β '' complexLens
    ∃ P : IsolatedMixedPlumbing β g complexLens (closedBall (0 : ℂ) R) p y (β p),
      ∃ r : ℝ, 0 < r ∧
        ∃ Ψ : PartialDiffeomorph PipingModel JFour PipingParameters X ∞,
          Ψ.source = pipingEndpointBox 0 r ∧ Ψ.target ⊆ P.neighborhood ∧
          (∀ q ∈ Ψ.source, P.plumbing.normalForm.chart (Ψ q) =
            (γ q.2.1-p + q.2.2 • (Complex.I * deriv γ 0),q.1)) ∧
          (∀ s ∈ ball (0 : ℝ) r, γ s ∈ interior complexLens ∧
            γ s-p ∈ ball (0 : ℂ) P.plumbing.radius ∧ β (γ s) ∈ P.neighborhood ∧
            Ψ (0,(s,0)) = β (γ s) ∧ Ψ.symm (β (γ s)) = (0,(s,0))) ∧
          Ψ (0,(0,0)) = g y ∧
          (∀ q ∈ Ψ.source, Ψ q ∈ cap ↔ q.2.1 = 0 ∧ q.2.2 = 0) ∧
          (∀ q ∈ Ψ.source, Ψ q ∈ disk ↔ q.1 = 0) ∧
          (∀ x ∈ Ψ.target, x ∈ cap ↔ (Ψ.symm x).2.1 = 0 ∧ (Ψ.symm x).2.2 = 0) ∧
          ∀ x ∈ Ψ.target, x ∈ disk ↔ (Ψ.symm x).1 = 0

end Poincare4D.ActualNativeWhitneyPipingLowerAdaptedChart
#print axioms Poincare4D.ActualNativeWhitneyPipingLowerAdaptedChart.nativeWhitneyPipingLowerAdaptedChartTarget
