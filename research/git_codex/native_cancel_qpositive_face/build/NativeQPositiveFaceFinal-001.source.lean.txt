import NativeQPositiveFaceCore
import NativeQHiFaceSign

/-! LEAD-004 Final. The actual DS202 pointwise theorem discharges the
Core's only temporary hypothesis. Original W/C/K/G, actual middle carrier,
literal Q and q positive region, and the given SAME-field Φ are retained. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveFaceFinal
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


open NativeQPositiveFaceTargets

/-- Exact frozen raw consumer, with real LEAD-002 and DS202 suppliers.
No sign, stay, face, tube, product or entry certificate remains as a premise. -/
theorem nativeQPositiveFaceTarget_holds [T2Space P] :
    nativeQPositiveFaceTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  NativeQPositiveFaceCore.nativeQPositiveFaceTarget_of_hiFaceSign
    NativeQHiFaceSign.nativeQHiFaceSignTarget_proof

#print axioms nativeQPositiveFaceTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveFaceFinal
