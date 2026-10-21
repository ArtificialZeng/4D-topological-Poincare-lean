import NativeRelativeCancelPairStripTarget
import NativeRelativeCancelModification
import NativeGoodCancelConsts

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeRelativeCancelPairStrip
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts
open NativeRelativeCancelModificationTargets NativeRelativeCancelPairStripTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Construct the actual cone, complete Good constants and original-field flow.
The relative modification Prop stays explicit in this adapter; Final below
discharges it with the already proved genuine end-relative producer. -/
theorem nativeRelativeCancelPairStripTarget_of_modification
    (Hmod : nativeRelativeCancelModificationTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
    nativeRelativeCancelPairStripTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hgood hchart hlt
  obtain ⟨C⟩ := exists_canonical_buffer_cone D F hp hq hg hε hgood hchart hlt
  obtain ⟨K, ⟨G⟩⟩ := GoodCancelConsts.nativeGoodCancelConstsTarget_holds
    (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) D F hg hp hq hε hgood hchart hlt C
  obtain ⟨Φ, hcurve, _⟩ := NativeCancelFlowLaws.exists_canonical_field_flow
    D F hp hq hg hε hchart hlt ⟨C,K⟩
  obtain ⟨g', hmod, hstrip, hno, hends⟩ := Hmod D F hg hp hq hε hchart hlt C K G Φ hcurve
  exact ⟨g', hmod, hstrip, hstrip.smooth, fun x hx => hmod.eqOn hx, hno, hends⟩

/-- Original native data suffice for smooth cancellation fixing the SAME
physical ends, including heights inside the numeric strip. No successful
constants, flow or relative equality is assumed as raw input. -/
theorem nativeRelativeCancelPairStripTarget_holds :
    nativeRelativeCancelPairStripTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  nativeRelativeCancelPairStripTarget_of_modification
    NativeRelativeCancelModification.nativeRelativeCancelModificationTarget_holds

#print axioms nativeRelativeCancelPairStripTarget_holds

end Poincare4D.NativeRelativeCriticalSwap.NativeRelativeCancelPairStrip
