import NativeQRegionGeometryRecoveryCore
import NativeQRegionWidth

/-! Final original DS199 six-field producer. The two numerical inputs of the
actual geometry core are discharged by the independent actual DS200 producer. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQRegionGeometryRecovery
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

/-- Original SAME-C/K/G six-field geometry target; no numeric, compactness,
normal-chart, height-band or desired geometry conclusion is a new premise. -/
theorem nativeQRegionGeometryTarget_proof [T2Space P] :
    nativeQRegionGeometryTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hp hq hg ε hε hchart hlt C K G
  have H := NativeQRegionWidthTargets.nativeQRegionWidthTarget_proof
    D F hp hq hg hε hchart hlt C K G
  exact NativeQRegionGeometryRecoveryCore.geometry_of_numeric
    D F hp hq hg hε hchart hlt C K H.1 H.2

#print axioms nativeQRegionGeometryTarget_proof
end Poincare4D.NativeRelativeCriticalSwap.NativeQRegionGeometryRecovery
