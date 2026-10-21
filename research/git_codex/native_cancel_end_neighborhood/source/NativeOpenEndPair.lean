import NativeOpenEndPairTarget
import NativeCancelEndNeighborhood
import NativeGoodCancelConsts

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeOpenEndPair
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


open NativeFiniteDisjointCancelTargets

open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets

/-- Original raw pair data internally produce every cone/Good/flow input
of the true open-end-neighborhood cancellation theorem. -/
theorem nativeOpenEndPairTarget_holds [T2Space P] :
    nativeOpenEndPairTarget (P:=P) (U:=U) (g:=g) := by
  intro a b data hg
  obtain ⟨C⟩ := exists_canonical_buffer_cone data.D data.F data.hp data.hq
    hg data.hε data.good data.chart data.gap
  obtain ⟨K,⟨G⟩⟩ := GoodCancelConsts.nativeGoodCancelConstsTarget_holds
    data.D data.F hg data.hp data.hq data.hε data.good data.chart data.gap C
  obtain ⟨Φ,hcurve,_⟩ := NativeCancelFlowLaws.exists_canonical_field_flow
    data.D data.F data.hp data.hq hg data.hε data.chart data.gap ⟨C,K⟩
  exact NativeCancelEndNeighborhood.nativeCancelEndNeighborhoodTarget_holds
    data.D data.F hg data.hp data.hq data.hε data.chart data.gap C K G Φ hcurve

#print axioms nativeOpenEndPairTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.NativeOpenEndPair
