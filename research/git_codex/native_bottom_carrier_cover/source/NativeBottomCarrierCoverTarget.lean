import NativeReachBottomLeaves
import NativeTubeHighQPositiveTarget

/-! Exact carrier-cover consumer of NativeReachBottomLeaves. No proof is asserted here. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeBottomCarrierCoverTargets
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



/-- This is definitionally the original frozen Prop; no raw hypothesis is added. -/
def nativeCarrierCoverTarget [T2Space P] : Prop :=
  NativeReachBottomLeaves.nativeCarrierCover (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)

#print nativeCarrierCoverTarget
#print NativeReachBottomLeaves.nativeCarrierCover
end Poincare4D.NativeRelativeCriticalSwap.NativeBottomCarrierCoverTargets
