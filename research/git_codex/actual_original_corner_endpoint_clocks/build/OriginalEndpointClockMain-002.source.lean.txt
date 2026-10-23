import ClosedAxisEndpointClocks
import OriginalCornerClockGeometryMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualOriginalCornerEndpointClocks
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open NormalTubeParallelTransversality ActualNativeStartData
open ActualHalfDiskLensCoordinates ActualHalfDiskSmoothDomainExtension
open WhitneyBoundaryRealization CleanArcRealization ActualNativeRoundPositionProducer
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- All four actual endpoint tangent clocks, for the original arbitrary fixed
source charts. No coorientation, volume-sign or open-clock premise is added. -/
theorem originalEndpointClockTarget_holds : originalEndpointClockTarget := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W F N B Φ c cM cleared
    hsource hzero hc hcM hgerm
  obtain ⟨hd,hdiam,hcircle⟩ :=
    ActualOriginalCornerClockGeometry.originalCornerClockGeometryTarget_holds
      X r s O T Q S a b A γL γR E W F N B Φ c cM cleared
      hsource hzero hc hcM hgerm
  exact endpoint_clocks_of_closed_axis_eq
    (Φ.symm ∘ globalHalfDiskMap B.beta)
    (Φ.symm ∘ originalSphereMap Q S b ∘ cM.symm)
    (Φ.symm ∘ cleared ∘ c.symm)
    (fun e he => (hd e (by rcases he with rfl | rfl <;> simp)).1)
    (fun e he => (hd e (by rcases he with rfl | rfl <;> simp)).2.1)
    (fun e he => (hd e (by rcases he with rfl | rfl <;> simp)).2.2)
    hdiam hcircle

end Poincare4D.ActualOriginalCornerEndpointClocks
