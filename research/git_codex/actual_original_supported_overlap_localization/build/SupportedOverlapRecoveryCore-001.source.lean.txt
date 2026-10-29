import SupportedOverlapRecoveryTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalSupportedOverlap
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars ActualOriginalTubeWindows
open ActualOriginalOpenWindows ActualOriginalAttachingCollar ActualOriginalFootProduct
open ActualOriginalFiniteMixedPlumbing ActualOriginalAnnularNormalTransition ActualFootProductIsotopy
open ActualOriginalFiniteSupportedKAggregate ActualResidualFamilyPhysicalRoom
open ActualOriginalSupportedEndpointCollars

/-- Actual window inverse gives a source q in the LARGER endpoint chart; its
proved injectivity identifies the actual tube input p with that SAME q. -/
theorem supportedOverlapRecoveryTarget_holds : supportedOverlapRecoveryTarget := by
  intro X _ _ _ _ cap g S C J D B H Q P RC RO i c link p hp hy
  obtain ⟨W⟩ := attachingWindowRecognitionTarget_holds X (branchBundle D i (B i)) c
  rw [←W.strict_range] at hy
  obtain ⟨q,hq⟩ := hy
  have hPhysical : endpointPhysical D B H Q P i p =
      endpointPhysical D B H Q P i
        (collarSource (branchBundle D i (B i)).center (branchBundle D i (B i)).P.plumbing.radius
          c.room.eps c.room.eta (strictToClosed q)) := hq.symm.trans (link.endpoint q).symm
  have hSource := endpointPhysical_injOn_new_domain D B H Q P RC RO i hp (link.domain q) hPhysical
  refine ⟨q,hSource,hq.symm,?_,?_,?_⟩
  · rw [←hq]
    exact W.native_chart_mark q
  · rw [←hq]
    exact W.physical_side q
  · rw [←hq]
    exact W.physical_frontier q

end Poincare4D.ActualOriginalSupportedOverlap
#print axioms Poincare4D.ActualOriginalSupportedOverlap.supportedOverlapRecoveryTarget_holds
