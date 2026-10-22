import InteriorHoleRadiiCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPureMarkedCutNextSpec
open Set Function Topology unitInterval
open GlobalSelfPlumbing (normalRadius portRadius)
open ThreeStageMeridian (meridianRadius faceRadius)

/-- Literal expanded radius consumer for the actual signed hole-coordinate
homotopy. The quotient-valued homotopy is the next author's task, not assumed. -/
theorem interiorHoleRadii_expanded :
  (∀ b, Continuous (interiorHoleRadii b)) ∧
  (∀ b, interiorHoleRadii b 0 = (portRadius,meridianRadius)) ∧
  interiorHoleRadii false 1 = (7/64,faceRadius) ∧
  interiorHoleRadii true 1 = (faceRadius,7/64) ∧
  ∀ b (t : I),
    (0 < (interiorHoleRadii b t).1 ∧ 0 < (interiorHoleRadii b t).2) ∧
    (‖(interiorHoleRadii b t).1‖ ≤ portRadius ∧ ‖(interiorHoleRadii b t).2‖ ≤ portRadius) ∧
    ((interiorHoleRadii b t).1 < normalRadius ∨
      (interiorHoleRadii b t).2 < normalRadius) := interiorHoleRadiiTarget_holds

#print axioms interiorHoleRadii_expanded
end Poincare4D.ActualPureMarkedCutNextSpec
