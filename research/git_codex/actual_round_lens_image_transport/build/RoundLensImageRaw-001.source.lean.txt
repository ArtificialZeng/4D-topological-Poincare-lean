import RoundLensImageMain

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
namespace Poincare4D.ActualRoundLensImageTransport
open WholeWhitneyCollar ActualRoundLensSource ActualRoundMixedTransport
open ManifoldRelativeImmersion ActualCollarImmersionBridge

/-- Literal complete boundary image with no added beta hypotheses. -/
theorem actual_round_boundary_image
    (X : Type) (β : ℂ → X) (α : ℂ → WholeWhitneyCollar.Plane)
    (hα : EqOn α roundLensFormula (closedBall (0:ℂ) 1)) :
    roundDiskMap β α '' sphere (0:ℂ) 1 =
      β '' (planeCoordinates ⁻¹' frontier lens) :=
  roundBoundaryImageTarget_holds X β α hα

/-- Literal complete interior image with no added beta hypotheses. -/
theorem actual_round_interior_image
    (X : Type) (β : ℂ → X) (α : ℂ → WholeWhitneyCollar.Plane)
    (hα : EqOn α roundLensFormula (closedBall (0:ℂ) 1)) :
    roundDiskMap β α '' ball (0:ℂ) 1 =
      β '' (planeCoordinates ⁻¹' interior lens) :=
  roundInteriorImageTarget_holds X β α hα

end Poincare4D.ActualRoundLensImageTransport
#print axioms Poincare4D.ActualRoundLensImageTransport.actual_round_boundary_image
#print axioms Poincare4D.ActualRoundLensImageTransport.actual_round_interior_image
