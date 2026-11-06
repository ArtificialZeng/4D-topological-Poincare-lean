import NativeWhitneyLowerTwistFitTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyLowerTwistFit
open ActualBoundaryTwistStrip (Plane Four)
open ClosedBoundaryTwistPatch (straightBaseline)
open ActualIntegerFrequencyTwistPatch (multiPatch addedSource)
open WholeWhitneyCollar (lens planeModel)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualNativeWhitneyLowerTwistChart
  (LowerTwistSource LowerTwistModel lowerTwistBaseline)
open ActualNativeWhitneyLowerTwistIsolation (lowerTwistOriginalSource lowerTwistClosedBox)

theorem nativeWhitneyLowerTwistFitTarget_literal :
    nativeWhitneyLowerTwistFitTarget ↔
      ∀ (X : Type) [TopologicalSpace X] [T2Space X]
        [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
        (β : ℂ → X) (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
        (r : ℝ) (V sphereSheet : Set X) (m : ℤ),
        0 < r → r ≤ 1/8 → lowerTwistClosedBox r ⊆ Ψ.source →
        MapsTo Ψ (lowerTwistClosedBox r) V →
        (∀ q ∈ lowerTwistClosedBox r, Ψ q ∈ sphereSheet ↔ q.2.1 = 0 ∧ q.2.2 = 0) →
        (∀ t ∈ closedBall (1/2 : ℝ) r, ∀ s ∈ closedBall (0 : ℝ) r,
          (lowerTwistOriginalSource (t,s) ∈ planeCoordinates ⁻¹' lens ↔ 0 ≤ s) ∧
          Ψ (lowerTwistBaseline t s) = β (lowerTwistOriginalSource (t,s)) ∧
          Ψ.symm (β (lowerTwistOriginalSource (t,s))) = lowerTwistBaseline t s) →
        (∀ q ∈ lowerTwistClosedBox r,
          Ψ q ∈ β '' (planeCoordinates ⁻¹' lens) ↔ q.1.2 = 0 ∧ q.2.2 = 0 ∧ 0 ≤ q.2.1) →
        ∃ δ : ℝ, LowerTwistFitData β Ψ r V sphereSheet δ m := Iff.rfl

end Poincare4D.ActualNativeWhitneyLowerTwistFit
#print axioms Poincare4D.ActualNativeWhitneyLowerTwistFit.nativeWhitneyLowerTwistFitTarget_literal
