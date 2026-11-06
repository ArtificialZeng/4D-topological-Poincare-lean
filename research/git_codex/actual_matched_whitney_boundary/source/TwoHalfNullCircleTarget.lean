import MatchedWhitneyPathsTarget
import ResidualMarkedPhase

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped unitInterval
open DifferentialGeometry.Topology
open Poincare4D.WhitneyBoundaryCircle

namespace Poincare4D.ActualMatchedWhitneyBoundary

/-- Exact half-parameter laws identify the supplied physical circle with the
quotient of the same concatenated loop. -/
def twoHalfNullCircleTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (x y : X)
    (a b : Path x y) (e : C(loopCircle,X)),
    (∀ s : unitInterval, e (firstHalf s) = a s) →
    (∀ s : unitInterval, e (secondHalf s) = b s) →
    (a.trans b.symm).Homotopic (Path.refl x) →
    e = pathToCircle (a.trans b.symm) ∧ e.Nullhomotopic

end Poincare4D.ActualMatchedWhitneyBoundary
#print axioms Poincare4D.ActualMatchedWhitneyBoundary.twoHalfNullCircleTarget
