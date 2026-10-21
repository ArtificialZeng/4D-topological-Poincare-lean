import NativeQRegionExitCore
import NativeQRegionGeometryRecovery

/-! Final original qRegion finite-exit producer. The exact DS199 geometry
interface of the actual Lyapunov core is discharged by its completed recovery. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQRegionExit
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


open GoodCancelConsts NativeQRegionGeometryTargets

open NativeQRegionExitTargets

/-- SAME C/K/G and the GIVEN actual same-S Flow: every point of the literal
qRegion leaves it in finite nonnegative time. No Hgeo or desired exit input. -/
theorem nativeQRegionExitTarget_proof [T2Space P] :
    nativeQRegionExitTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  NativeQRegionExitCore.nativeQRegionExitTarget_of_geometry
    NativeQRegionGeometryRecovery.nativeQRegionGeometryTarget_proof

#print axioms nativeQRegionExitTarget_proof
end Poincare4D.NativeRelativeCriticalSwap.NativeQRegionExit
