import NativeReachBottomLeaves
import NativeQPositiveFaceFinal

/-! Exact small-product hi-face consumer of NativeReachBottomLeaves. No proof is asserted here. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeHiFaceSmallProductMiddleTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance



/-- Unchanged original raw small-product face obligation. -/
def nativeHiFaceSmallProductMiddleTarget [T2Space P] : Prop :=
  NativeReachBottomLeaves.nativeHiFaceSmallProductMiddle (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)
#print nativeHiFaceSmallProductMiddleTarget
#print NativeReachBottomLeaves.nativeHiFaceSmallProductMiddle
end Poincare4D.NativeRelativeCriticalSwap.NativeHiFaceSmallProductMiddleTargets
