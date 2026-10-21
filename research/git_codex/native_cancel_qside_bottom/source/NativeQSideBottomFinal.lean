import NativeQSideBottomCore

/-! The actual q lower-face, q negative-region and q-axis consumers on the
same original W. This Final has no unproved dynamical or geometric premise.
The separate support-case Core retains DS203 explicitly until its real proof
has a passing receipt. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomFinal
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeCancelOutsideTargets
open NativeFullCancelConstsTargets NativeLevelTransitionTargets NativeCancelHdBTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance


open NativeQSideBottomTargets

theorem nativeQSideBottomTarget_holds [T2Space P] :
    nativeQSideBottomTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  NativeQSideBottomCore.nativeQSideBottomTarget_holds

#print axioms nativeQSideBottomTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomFinal
