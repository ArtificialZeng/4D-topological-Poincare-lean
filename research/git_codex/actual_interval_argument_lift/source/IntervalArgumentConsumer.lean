import IntervalArgumentCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Classical unitInterval
namespace Poincare4D.ActualIntervalArgumentLift
open ActualIntegerFramingObstruction

/-- Exact expanded original path target; no successful argument is supplied. -/
theorem intervalArgument_raw_consumer :
    ∀ ell : C(I,Punctured), ∃ alpha : C(I,ℝ),
      ∀ t : I, Complex.exp ((alpha t : ℂ)*Complex.I)=normalizedValue (ell t) :=
  intervalArgumentLiftTarget_holds

/-- SAME path, a produced continuous real argument and its endpoint data. -/
theorem intervalArgument_unit_consumer (ell : C(I,Punctured))
    (h0 : (ell 0).val=1) (h1 : (ell 1).val=1) :
    ∃ alpha : C(I,ℝ),
      (∀ t : I, Complex.exp ((alpha t : ℂ)*Complex.I)=normalizedValue (ell t)) ∧
      Complex.exp ((alpha 0 : ℂ)*Complex.I)=1 ∧
      Complex.exp ((alpha 1 : ℂ)*Complex.I)=1 ∧
      ∃ n : ℤ, alpha 1-alpha 0=2*Real.pi*(n : ℝ) := by
  obtain ⟨ha0,ha1⟩ := intervalArgument_unit_endpoints ell h0 h1
  have he : ell 1=ell 0 := Subtype.ext (h1.trans h0.symm)
  exact ⟨intervalArgument ell,intervalArgument_phase ell,ha0,ha1,
    argument_endpoint_integral ell (intervalArgument ell) (intervalArgument_phase ell) he⟩

end Poincare4D.ActualIntervalArgumentLift
#print axioms Poincare4D.ActualIntervalArgumentLift.intervalArgument_raw_consumer
#print axioms Poincare4D.ActualIntervalArgumentLift.intervalArgument_unit_consumer
