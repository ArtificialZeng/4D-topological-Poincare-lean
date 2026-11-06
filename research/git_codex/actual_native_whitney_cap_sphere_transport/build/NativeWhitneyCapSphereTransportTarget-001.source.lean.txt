import ExactRadiusSphereCore
import CompressionHemisphereRankMain
import OriginalMixedTransportCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyCapSphereTransport
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel NativeMixedSurjectiveOn)
open ActualOriginalMixedTransversality (PlaneMixedSurjectiveOn)

/-- The exact original closed-cap sphere is regular over every interior
source point. Native mixed surjectivity transfers at each such preimage. -/
def nativeWhitneyCapSphereTransportTarget : Prop :=
  ∀ R : ℝ, 0 < R →
    let q := fun p : CellBoundary 3 => R • CompressionSphere.sxy p
    ContMDiff SphereModel IPlane ∞ q ∧ range q = closedBall (0 : ℂ) R ∧
    (∀ p, q p ∈ ball (0 : ℂ) R → Surjective (mfderiv SphereModel IPlane q p)) ∧
    ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
      [IsManifold JFour ∞ X] (d g : ℂ → X) (K : Set ℂ),
      ContMDiff IPlane JFour ∞ d → ContMDiff IPlane JFour ∞ g →
      PlaneMixedSurjectiveOn d g (K ×ˢ closedBall (0 : ℂ) R) →
      (∀ z ∈ K, d z ∉ g '' sphere (0 : ℂ) R) →
      NativeMixedSurjectiveOn d (g ∘ q) (K ×ˢ univ)

end Poincare4D.ActualNativeWhitneyCapSphereTransport
#print axioms Poincare4D.ActualNativeWhitneyCapSphereTransport.nativeWhitneyCapSphereTransportTarget
