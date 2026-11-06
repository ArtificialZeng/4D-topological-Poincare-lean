import TwoHalfNullCircleTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped unitInterval
open DifferentialGeometry.Topology
open Poincare4D.WhitneyBoundaryCircle

namespace Poincare4D.ActualMatchedWhitneyBoundary

theorem twoHalfNullCircle_exact : twoHalfNullCircleTarget ↔
(  ∀ (X : Type) [TopologicalSpace X] (x y : X)
    (a b : Path x y) (e : C(loopCircle,X)),
    (∀ s : unitInterval, e (firstHalf s) = a s) →
    (∀ s : unitInterval, e (secondHalf s) = b s) →
    (a.trans b.symm).Homotopic (Path.refl x) →
    e = pathToCircle (a.trans b.symm) ∧ e.Nullhomotopic) := Iff.rfl

end Poincare4D.ActualMatchedWhitneyBoundary
#print axioms Poincare4D.ActualMatchedWhitneyBoundary.twoHalfNullCircle_exact
