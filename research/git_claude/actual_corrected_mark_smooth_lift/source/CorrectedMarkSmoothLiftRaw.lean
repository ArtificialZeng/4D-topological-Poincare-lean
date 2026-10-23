import CorrectedMarkSmoothLiftTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCorrectedMarkSmoothLiftNext
open Set Metric Topology
open scoped ContDiff
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Plane normalRadius)

/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (h : correctedMarkSmoothLiftTarget) :
  -- 1. smooth lifts and their inverses, for EVERY integer, on the FULL real domain
  (∀ m : ℤ, ContDiff ℝ ∞ (lift m) ∧ ContDiff ℝ ∞ (lift (-m)) ∧
    (∀ p, lift (-m) (lift m p) = p) ∧ (∀ p, lift m (lift (-m) p) = p)) ∧
  -- 2. the physical coordinate pair is smooth
  (∀ (n : ℕ) (sign : Fin n → Bool), ContDiff ℝ ∞ (physical sign)) ∧
  -- 3–5. the literal markingTwist / correctedMark / canonical outside representative, every parameter
  (∀ (n : ℕ) (sign : Fin n → Bool) (t : ℝ) (w : GlobalPlumbingPushOff.NormalDisk),
    ((FiniteCorrectedOuterMark.markingTwist sign ((FiniteOuterCoordinates.circleCoordinate n).symm (t:loopCircle),w)).1 : Plane) = FiniteKinkPorts.outerRadius n • (Circle.exp (2*Real.pi*t) : ℂ) ∧
    ((FiniteCorrectedOuterMark.markingTwist sign ((FiniteOuterCoordinates.circleCoordinate n).symm (t:loopCircle),w)).2 : Plane) = (lift (FiniteCorrectedOuterMark.correction sign) (t,(w:Plane))).2 ∧
    FiniteCorrectedOuterMark.correctedMark sign ((FiniteOuterCoordinates.circleCoordinate n).symm (t:loopCircle),w) =
      FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkPorts.outerMark (FiniteCorrectedOuterMark.markingTwist sign ((FiniteOuterCoordinates.circleCoordinate n).symm (t:loopCircle),w))) ∧
    (((FiniteKinkPorts.outerMark (FiniteCorrectedOuterMark.markingTwist sign ((FiniteOuterCoordinates.circleCoordinate n).symm (t:loopCircle),w))).1 : Plane), ((FiniteKinkPorts.outerMark (FiniteCorrectedOuterMark.markingTwist sign ((FiniteOuterCoordinates.circleCoordinate n).symm (t:loopCircle),w))).2 : Plane)) =
      physical sign (t,(w:Plane)) ∧
    ‖((FiniteCorrectedOuterMark.markingTwist sign ((FiniteOuterCoordinates.circleCoordinate n).symm (t:loopCircle),w)).2 : Plane)‖ = ‖(w:Plane)‖ ∧
    (‖((FiniteCorrectedOuterMark.markingTwist sign ((FiniteOuterCoordinates.circleCoordinate n).symm (t:loopCircle),w)).2 : Plane)‖ = normalRadius ↔ ‖(w:Plane)‖ = normalRadius)) := h

end Poincare4D.ActualCorrectedMarkSmoothLiftNext

#print axioms Poincare4D.ActualCorrectedMarkSmoothLiftNext.exactRaw
