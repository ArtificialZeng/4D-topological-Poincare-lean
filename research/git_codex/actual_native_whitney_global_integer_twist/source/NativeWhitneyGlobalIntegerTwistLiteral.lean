import NativeWhitneyGlobalIntegerTwistTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyGlobalIntegerTwist
open WholeWhitneyCollar (lens)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualNativeWhitneyLowerTwistChart (LowerTwistSource LowerTwistModel)
open ActualNativeWhitneyLowerTwistIsolation
  (lowerTwistClosedBox LowerTwistIsolationData lowerTwistOriginalBoundaryClean)
open ActualNativeWhitneyLowerTwistFit
open ActualNativeWhitneyLowerTwistPasting (lowerTwistHomotopy)
open ActualIntegerFrequencyTwistPatch (addedSource)
open ClosedBoundaryTwistPatch (straightBaseline)

theorem nativeWhitneyGlobalIntegerTwist_literal : nativeWhitneyGlobalIntegerTwistTarget ↔ (
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (ε : ℝ) (tubeTarget sphereSheet forbidden : Set X) (m : ℤ),
    ContMDiff IPlane JFour ∞ β →
    (∀ z ∈ planeCoordinates ⁻¹' lens,
      Injective (mfderiv IPlane JFour β z) ∧ JFour.IsInteriorPoint (β z)) →
    lowerTwistOriginalBoundaryClean β →
    (∀ q ∈ Ψ.source, Ψ q ∈ sphereSheet ↔ q.2.1 = 0 ∧ q.2.2 = 0) →
    LowerTwistIsolationData β ε Ψ tubeTarget forbidden →
    ∃ (r δ : ℝ) (V : Set X), IsOpen V ∧ V ⊆ tubeTarget ∧
      IsCompact (Ψ '' lowerTwistClosedBox r) ∧ Ψ '' lowerTwistClosedBox r ⊆ V ∧
      Disjoint V (β '' ((planeCoordinates ⁻¹' lens) \ ActualNativeWhitneyLowerTwistIsolation.lowerTwistDiskRoom ε)) ∧
      GlobalIntegerTwistData β Ψ r V sphereSheet forbidden δ m) := Iff.rfl

end Poincare4D.ActualNativeWhitneyGlobalIntegerTwist
#print axioms Poincare4D.ActualNativeWhitneyGlobalIntegerTwist.nativeWhitneyGlobalIntegerTwist_literal
