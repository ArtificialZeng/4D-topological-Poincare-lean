import RoundLensImageCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
namespace Poincare4D.ActualRoundLensImageTransport
open WholeWhitneyCollar ActualRoundLensSource ActualRoundMixedTransport
open ManifoldRelativeImmersion ActualCollarImmersionBridge

/-- Same beta's full original lens-frontier image. -/
theorem roundBoundaryImageTarget_holds : roundBoundaryImageTarget := by
  intro X β α hα
  exact roundDiskMap_image_of_formula_image β α hα _ _ sphere_subset_closedBall
    roundLensFormula_image_sphere

/-- Same beta's full original lens-interior image. -/
theorem roundInteriorImageTarget_holds : roundInteriorImageTarget := by
  intro X β α hα
  exact roundDiskMap_image_of_formula_image β α hα _ _ ball_subset_closedBall
    roundLensFormula_image_ball

end Poincare4D.ActualRoundLensImageTransport
#print axioms Poincare4D.ActualRoundLensImageTransport.roundBoundaryImageTarget_holds
#print axioms Poincare4D.ActualRoundLensImageTransport.roundInteriorImageTarget_holds
