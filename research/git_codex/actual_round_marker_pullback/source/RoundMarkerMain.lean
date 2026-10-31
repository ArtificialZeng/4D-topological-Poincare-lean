import RoundMarkerCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRoundMarkerPullback
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualSameGProtectedAmbientCollar
open ActualSameGNormalDiskRounding ActualSameGInverseNormalDiskControl
open ActualUnitCapWholeOuterMark ActualOriginalFiniteSourceFootNormalization
open ActualRealizedPlumbingCut ActualWholeFiniteCutComparison ActualPlumbingCutPresentation
open ActualProtectedMarkedWholeCut ActualSameGMarkedRadialGauge
open ActualContinuousNormalDiskRounding ActualProtectedRoundMarkedWholeCut
open ActualSameGNormalInverseComparison

theorem roundMarkerPullbackTarget_holds : roundMarkerPullbackTarget := by
  intro X _ _ _ _ cap g C P G c β a S R U Dov B W n κ sign aCut rCut haCut Rc Q hr M D
  refine ⟨{
    inverse_base := actual_parameter_inverse_base Q
    inverse_normal := actual_parameter_inverse_normal Q
    physical := actual_pointwise_physical Q
    direction := actualUnitDirection Dov
    direction_value := actual_radial_reading Dov D
    unit_pullback := actual_unit_pullback Q hr
    model_base := actual_source_marker_base Q hr
    model_normal := actual_source_marker_normal Q hr
    source_direction := actualSourceDirection Dov
    source_direction_value := fun _ => rfl
    source_model_base := ?_
    source_model_normal := ?_
  }⟩
  · intro phi
    rw [actual_source_marker_base Q hr]
    change FiniteKinkPorts.outerRadius n • star (star phi.val)=_
    rw [star_star]
  · intro phi
    exact actual_source_marker_normal Q hr (conjugateCircle phi)

end Poincare4D.ActualRoundMarkerPullback
#print axioms Poincare4D.ActualRoundMarkerPullback.roundMarkerPullbackTarget_holds
