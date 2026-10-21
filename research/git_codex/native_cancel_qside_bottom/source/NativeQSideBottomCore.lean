import NativeQSideConclusions
import NativeQSideSupport
import NativeQSideOutside

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomCore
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


open NativeQSideBottomTargets NativeQSideBottom

theorem nativeQSideBottomTarget_holds [T2Space P] :
    nativeQSideBottomTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve
  exact {
    face_bottom := fun y hy hu=>exists_f_le_a'_of_face D F hg hp hq hε hchart hlt C K G Φ hcurve hy hu
    negative_until := fun x hx t hF=>cancellationFlow_mem_qNegativeRegion_until D F hg hp hq hε hchart hlt C K G Φ hcurve hx hF
    negative_exit := fun x hx=>exists_exit_qNegativeRegion D F hg hp hq hε hchart hlt C K G Φ hcurve hx
    negative_face := fun x hx=>exists_reach_face_of_mem_qNegativeRegion D F hg hp hq hε hchart hlt C K G Φ hcurve hx
    negative_bottom := fun x hx=>exists_f_le_a'_of_mem_qNegativeRegion D F hg hp hq hε hchart hlt C K G Φ hcurve hx
    region_face_bottom := fun x hx hu=>exists_f_le_a'_of_mem_qRegion_face D F hg hp hq hε hchart hlt C K G Φ hcurve hx hu
    q_negative := q_mem_qNegativeRegion D F hg hp hq hε hchart hlt C K G Φ hcurve
    axis_until := fun x hx t hF=>cancellationFlow_mem_qAxis_until D F hg hp hq hε hchart hlt C K G Φ hcurve hx hF
    axis_reach_q := fun x hx=>exists_reach_q_of_mem_qAxis D F hg hp hq hε hchart hlt C K G Φ hcurve hx
    axis_bottom := fun x hx=>exists_f_le_a'_of_mem_qAxis D F hg hp hq hε hchart hlt C K G Φ hcurve hx
    positive_axis := fun x hx hv=>mem_qAxis_of_mem_qPositiveRegion D F hg hp hq hε hchart hlt C K G Φ hcurve hx hv
    positive_negative := fun x hx hu=>mem_qNegativeRegion_of_mem_qPositiveRegion D F hg hp hq hε hchart hlt C K G Φ hcurve hx hu }

#print axioms nativeQSideBottomTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomCore
