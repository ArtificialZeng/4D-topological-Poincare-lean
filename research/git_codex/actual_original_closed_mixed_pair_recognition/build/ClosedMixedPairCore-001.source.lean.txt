import ClosedMixedPairImages

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalClosedMixedPairs
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualDoublePointPlumbing
open ActualOriginalFiniteMixedPlumbing

/-- Whole-source actual setwise pair recognition, with the actual chart as
the literal pointwise coordinate map. No successful recognition is an input. -/
theorem closedMixedPairRecognitionTarget_holds : closedMixedPairRecognitionTarget := by
  intro X _ _ _ _ f g S K x y q P
  exact ⟨{
    toModel := closedMixedCellHomeomorph P
    toModel_apply := closedMixedCellHomeomorph_apply P
    left_source_preimage := closedMixed_left_source_preimage P
    right_source_preimage := closedMixed_right_source_preimage P
    left_model_image := closedMixed_left_model_image P
    right_model_image := closedMixed_right_model_image P
    common_image := closedMixed_common_image P }⟩

/-- Apply recognition to the literal existing localData, preserving all
simultaneous separation and compact support. Empty families remain included. -/
theorem finiteMixedPairRecognitionTarget_holds : finiteMixedPairRecognitionTarget := by
  intro X _ _ _ _ f g S K Q p
  exact closedMixedPairRecognitionTarget_holds X f g S K p.val.1 p.val.2
    (f p.val.1) (Q.localData p)

end Poincare4D.ActualOriginalClosedMixedPairs
#print axioms Poincare4D.ActualOriginalClosedMixedPairs.closedMixedPairRecognitionTarget_holds
#print axioms Poincare4D.ActualOriginalClosedMixedPairs.finiteMixedPairRecognitionTarget_holds
