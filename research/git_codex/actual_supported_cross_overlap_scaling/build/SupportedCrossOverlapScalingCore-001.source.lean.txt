import RecoveredCrossAgreementCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSupportedCrossOverlapScaling
open Set Function Filter Metric Topology unitInterval
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars
open ActualOriginalTubeWindows ActualOriginalAttachingCollar ActualOriginalOpenWindows
open ActualFootProductIsotopy ActualOriginalFiniteSupportedKAggregate ActualResidualFamilyPhysicalRoom
open ActualOriginalSupportedEndpointCollars ActualSupportedEndpointMatchingWindows
open ActualOriginalSupportedOverlap ActualNativeCellCollapse

/-- Supply actual bounded matching windows and actual Loc from old residual
geometry; then prove all-time agreement with SAME stored Cx, not a new cell path. -/
theorem supportedCrossOverlapScalingTarget_holds : supportedCrossOverlapScalingTarget := by
  intro X _ _ _ _ cap g S C J D B H Lold Cx Q P RC RO E hResidual hSource
  obtain ⟨M⟩ := supportedEndpointMatchingWindowsTarget_holds X cap g S C J D B H Q P RC RO E
    (crossEpsBound D B H Lold Cx) (crossEtaBound D B H Lold Cx)
    (fun i => (Cx.collars i).shrink.collar.room.eps_pos)
    (fun i => (Cx.collars i).shrink.collar.room.eta_pos)
  obtain ⟨Loc⟩ := supportedOverlapLocalizationTarget_holds X cap g S C J D B H Q P RC RO E
    (crossEpsBound D B H Lold Cx) (crossEtaBound D B H Lold Cx) M hResidual hSource
  exact ⟨{
    matching := M
    localization := Loc
    joint_continuous := tube_normal_scale_joint_continuous
    start := tube_normal_scale_start
    finish := tube_normal_scale_finish
    zero_fixed := tube_normal_scale_zero
    source_fixed := tube_normal_scale_source
    domain_scale := supported_overlap_normal_scale_domain D B H Lold Cx Q P RC RO E M Loc
    cell_agreement := actual_supported_overlap_cell_agreement D B H Lold Cx Q P RC RO E M Loc
  }⟩

end Poincare4D.ActualSupportedCrossOverlapScaling
#print axioms Poincare4D.ActualSupportedCrossOverlapScaling.supportedCrossOverlapScalingTarget_holds
