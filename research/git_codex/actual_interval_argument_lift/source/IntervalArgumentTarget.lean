import PuncturedWinding

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Classical unitInterval
namespace Poincare4D.ActualIntervalArgumentLift
open ActualIntegerFramingObstruction

/-- An actual real argument of the original nonzero interval path. -/
def HasIntervalArgument (ell : C(I,Punctured)) (alpha : C(I,ℝ)) : Prop :=
  ∀ t : I, Complex.exp ((alpha t : ℂ)*Complex.I)=normalizedValue (ell t)

/-- No lift, successful homotopy, endpoint integer or winding is an input. -/
def intervalArgumentLiftTarget : Prop :=
  ∀ ell : C(I,Punctured), ∃ alpha : C(I,ℝ), HasIntervalArgument ell alpha

#print axioms intervalArgumentLiftTarget
end Poincare4D.ActualIntervalArgumentLift
