import NativeWhitneyCapSphereTransportTarget


noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyCapSphereTransport
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel NativeMixedSurjectiveOn)
open ActualOriginalMixedTransversality (PlaneMixedSurjectiveOn)

theorem nativeWhitneyCapSphereTransport_literal :
    nativeWhitneyCapSphereTransportTarget ↔ (
  ∀ R : ℝ, 0 < R →
    let q := fun p : CellBoundary 3 => R • CompressionSphere.sxy p
    ContMDiff SphereModel IPlane ∞ q ∧ range q = closedBall (0 : ℂ) R ∧
    (∀ p, q p ∈ ball (0 : ℂ) R → Surjective (mfderiv SphereModel IPlane q p)) ∧
    ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
      [IsManifold JFour ∞ X] (d g : ℂ → X) (K : Set ℂ),
      ContMDiff IPlane JFour ∞ d → ContMDiff IPlane JFour ∞ g →
      PlaneMixedSurjectiveOn d g (K ×ˢ closedBall (0 : ℂ) R) →
      (∀ z ∈ K, d z ∉ g '' sphere (0 : ℂ) R) →
      NativeMixedSurjectiveOn d (g ∘ q) (K ×ˢ univ)) := Iff.rfl

end Poincare4D.ActualNativeWhitneyCapSphereTransport
#print axioms Poincare4D.ActualNativeWhitneyCapSphereTransport.nativeWhitneyCapSphereTransport_literal
