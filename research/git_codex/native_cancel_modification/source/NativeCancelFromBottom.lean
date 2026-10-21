import NativeCancelReachTop
import NativeCancelModificationCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelFromBottom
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


open NativeCancelModificationTargets
/-- The precise remaining whole-strip input is now a SINGLE raw bottom
reach Prop; the upper reach Prop has been discharged conditionally from it. -/
theorem nativeCancelModificationTarget_of_bottom [T2Space P]
    (HB : nativeReachBottomTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
    nativeCancelModificationTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  NativeCancelModificationCore.nativeCancelModificationTarget_of_reach HB
    (NativeCancelReachTop.nativeReachTopTarget_of_bottom HB)
end Poincare4D.NativeRelativeCriticalSwap.NativeCancelFromBottom
