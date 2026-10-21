import NativeCancelPairStripTarget
import NativeGoodCancelConsts

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelPairStripCore
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts
open NativeCancelModificationTargets NativeCancelPairStripTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- The only missing premise is the exact frozen modification Prop from LEAD-005.
The actual cone, complete Good constants and same-field global flow are outputs
of their real producers, all on the original capped cylinder. -/
theorem nativeCancelPairStripTarget_of_modification
    (Hmod : nativeCancelModificationTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
    nativeCancelPairStripTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hgood hchart hlt
  obtain ⟨C⟩ := exists_canonical_buffer_cone D F hp hq hg hε hgood hchart hlt
  obtain ⟨K, ⟨G⟩⟩ := GoodCancelConsts.nativeGoodCancelConstsTarget_holds
    (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) D F hg hp hq hε hgood hchart hlt C
  obtain ⟨Φ, hcurve, _⟩ := NativeCancelFlowLaws.exists_canonical_field_flow
    D F hp hq hg hε hchart hlt ⟨C,K⟩
  obtain ⟨g', hmod, hstrip, hno⟩ := Hmod D F hg hp hq hε hchart hlt C K G Φ hcurve
  exact ⟨g', hmod, hstrip, hstrip.smooth, fun x hx => hmod.eqOn hx, hno⟩

end Poincare4D.NativeRelativeCriticalSwap.NativeCancelPairStripCore
