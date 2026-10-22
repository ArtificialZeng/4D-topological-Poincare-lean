import PureMarkedCutNextTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPureMarkedCutNextSpec
open Set Function Topology unitInterval
open GlobalSelfPlumbing (normalRadius portRadius)
open ThreeStageMeridian (meridianRadius faceRadius)

/-- Original source-hole radii moved to the ORIGINAL inner torus, keeping the
other-field homotopy and signed angular formulas of PushoffDisk unchanged. -/
def interiorHoleRadii (b : Bool) (t : ℝ) : ℝ × ℝ :=
  if b then ((1-t)*portRadius+t*faceRadius, (1-t)*meridianRadius+t*(7/64))
  else (max (7/64) (portRadius-2*(portRadius-7/64)*t),
    max meridianRadius (meridianRadius+2*(faceRadius-meridianRadius)*(t-1/2)))

def interiorHoleRadiiTarget : Prop :=
  (∀ b, Continuous (interiorHoleRadii b)) ∧
  (∀ b, interiorHoleRadii b 0 = (portRadius,meridianRadius)) ∧
  interiorHoleRadii false 1 = (7/64,faceRadius) ∧
  interiorHoleRadii true 1 = (faceRadius,7/64) ∧
  ∀ b (t : I),
    (0 < (interiorHoleRadii b t).1 ∧ 0 < (interiorHoleRadii b t).2) ∧
    (‖(interiorHoleRadii b t).1‖ ≤ portRadius ∧ ‖(interiorHoleRadii b t).2‖ ≤ portRadius) ∧
    ((interiorHoleRadii b t).1 < normalRadius ∨
      (interiorHoleRadii b t).2 < normalRadius)

#print axioms interiorHoleRadiiTarget
end Poincare4D.ActualPureMarkedCutNextSpec
