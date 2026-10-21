import NativeReachBottomLeaves

/-! Exact q-region-bottom consumer of NativeReachBottomLeaves. No proof is asserted here. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQRegionBottomAssemblyTargets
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



/-- Definitionally identical to the original raw q-region-bottom obligation. -/
def nativeQRegionBottomAssemblyTarget [T2Space P] : Prop :=
  NativeReachBottomLeaves.nativeQRegionBottom (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)
#print nativeQRegionBottomAssemblyTarget
#print NativeReachBottomLeaves.nativeQRegionBottom
end Poincare4D.NativeRelativeCriticalSwap.NativeQRegionBottomAssemblyTargets
