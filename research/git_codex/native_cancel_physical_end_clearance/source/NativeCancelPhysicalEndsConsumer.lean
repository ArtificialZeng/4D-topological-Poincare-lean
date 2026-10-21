import NativeCancelEndProfile
import NativeCancelInterpolationEndDefect

/-! Frozen raw physical-end agreement for the SAME supplied cancellation flow
on the original capped W. Existing support clearance is not a new premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelPhysicalEnds
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Exact frozen original-W raw target, with the given Φ and no added
physical-end clearance or desired end-trajectory input. -/
theorem exact_frozen_raw_consumer :
    nativeGivenFlowPhysicalEndAgreementTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  nativeGivenFlowPhysicalEndAgreementTarget_holds

#print exact_frozen_raw_consumer
#print axioms exact_frozen_raw_consumer
#print transit_modified_height_on_physical_ends
end Poincare4D.NativeRelativeCriticalSwap.NativeCancelPhysicalEnds
