import NativeBottomCarrierCoverTarget
import NativeQSideSupport

/-! Exact carrier-cover consumer of NativeReachBottomLeaves. No proof is asserted here. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeBottomCarrierCoverCore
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



/-- Consume LEAD008's already proved support cases, preserving the exact raw
native carrier-cover consumer. DS203 is the sole explicit remaining input. -/
theorem nativeCarrierCover_of_tubeHigh [T2Space P]
    (Hhigh : NativeTubeHighQPositiveTargets.nativeTubeHighQPositiveTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
    NativeReachBottomLeaves.nativeCarrierCover (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve x hx
  have hcases := NativeQSideBottomCore.nativeSupportCasesTarget_of_tubeHigh Hhigh
    D F hg hp hq hε hchart hlt C K G Φ hcurve x hx
  rcases hcases with hpball | hmiddle | hqregion
  · exact Or.inl (Or.inl hpball)
  · exact Or.inl (Or.inr hmiddle)
  · exact Or.inr hqregion

/-- Same proved Core exposed through the definitionally unchanged frozen Target. -/
theorem nativeCarrierCoverTarget_of_tubeHigh [T2Space P]
    (Hhigh : NativeTubeHighQPositiveTargets.nativeTubeHighQPositiveTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
    NativeBottomCarrierCoverTargets.nativeCarrierCoverTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  nativeCarrierCover_of_tubeHigh Hhigh

end Poincare4D.NativeRelativeCriticalSwap.NativeBottomCarrierCoverCore
