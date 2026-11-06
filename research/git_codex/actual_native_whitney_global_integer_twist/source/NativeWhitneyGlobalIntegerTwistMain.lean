import NativeWhitneyGlobalIntegerTwistCore
import NativeWhitneyLowerTwistFitCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyGlobalIntegerTwist
open WholeWhitneyCollar (lens)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates isCompact_lens)
open ActualNativeWhitneyLowerTwistChart (LowerTwistSource LowerTwistModel)
open ActualNativeWhitneyLowerTwistFit
open ActualNativeWhitneyLowerTwistPasting (lowerTwistHomotopy nativeWhitneyLowerTwistPastingTarget_holds)
open ActualNativeWhitneyLowerTwistIsolation (lowerTwistOriginalSource lowerTwistClosedBox)
open ActualNativeWhitneyLowerTwistChart (lowerTwistBaseline)
open ActualIntegerFrequencyTwistPatch (addedSource)
open ClosedBoundaryTwistPatch (straightBaseline)

theorem nativeWhitneyGlobalIntegerTwistTarget_holds : nativeWhitneyGlobalIntegerTwistTarget :=
  nativeWhitneyGlobalIntegerTwistTarget_of_fit
    ActualNativeWhitneyLowerTwistFit.nativeWhitneyLowerTwistFitTarget_holds

/-- Consume the actual fitter in the original selected room, retaining its same radius. -/
theorem nativeWhitneyGlobalIntegerTwistAtRoom
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (r : ℝ) (V sphereSheet forbidden : Set X) (m : ℤ)
    (hβ : ContMDiff IPlane JFour ∞ β)
    (hOld : ∀ z ∈ planeCoordinates ⁻¹' lens,
      Injective (mfderiv IPlane JFour β z) ∧ JFour.IsInteriorPoint (β z))
    (hClean : ActualNativeWhitneyLowerTwistIsolation.lowerTwistOriginalBoundaryClean β)
    (hr : 0 < r) (hrSmall : r ≤ 1/8) (hBox : lowerTwistClosedBox r ⊆ Ψ.source)
    (hRoom : Ψ '' lowerTwistClosedBox r ⊆ V) (hAvoid : Disjoint V forbidden)
    (hSphere : ∀ q ∈ Ψ.source, Ψ q ∈ sphereSheet ↔ q.2.1 = 0 ∧ q.2.2 = 0)
    (hBaseline : ∀ t ∈ closedBall (1/2 : ℝ) r, ∀ s ∈ closedBall (0 : ℝ) r,
      (lowerTwistOriginalSource (t,s) ∈ planeCoordinates ⁻¹' lens ↔ 0 ≤ s) ∧
      Ψ (lowerTwistBaseline t s) = β (lowerTwistOriginalSource (t,s)) ∧
      Ψ.symm (β (lowerTwistOriginalSource (t,s))) = lowerTwistBaseline t s)
    (hOldDisk : ∀ q ∈ lowerTwistClosedBox r,
      Ψ q ∈ β '' (planeCoordinates ⁻¹' lens) ↔ q.1.2 = 0 ∧ q.2.2 = 0 ∧ 0 ≤ q.2.1) :
    ∃ δ, GlobalIntegerTwistData β Ψ r V sphereSheet forbidden δ m :=
  nativeWhitneyGlobalIntegerTwistAtRoom_of_fit
    ActualNativeWhitneyLowerTwistFit.nativeWhitneyLowerTwistFitTarget_holds X β Ψ r V
    sphereSheet forbidden m hβ hOld hClean hr hrSmall hBox hRoom hAvoid hSphere hBaseline hOldDisk

end Poincare4D.ActualNativeWhitneyGlobalIntegerTwist
#print axioms Poincare4D.ActualNativeWhitneyGlobalIntegerTwist.nativeWhitneyGlobalIntegerTwistTarget_holds
