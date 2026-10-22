import IntervalArgumentTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Classical unitInterval
namespace Poincare4D.ActualIntervalArgumentLift
open ActualIntegerFramingObstruction
local instance : Fact ((0 : ℝ)<1) := ⟨one_pos⟩

/-- Actual normalized phase path, in the existing period-one covering. -/
def intervalPhaseTurns (ell : C(I,Punctured)) : C(I,Turns) :=
  circleParameterInverse.comp (phase.comp ell)

def initialIntervalTurn (ell : C(I,Punctured)) : ℝ :=
  Classical.choose (QuotientAddGroup.mk_surjective (intervalPhaseTurns ell 0))

theorem initialIntervalTurn_spec (ell : C(I,Punctured)) :
    ((initialIntervalTurn ell : ℝ) : Turns)=intervalPhaseTurns ell 0 :=
  Classical.choose_spec (QuotientAddGroup.mk_surjective (intervalPhaseTurns ell 0))

/-- The covering theorem PRODUCES the interval lift at the actual initial phase. -/
def intervalTurnLift (ell : C(I,Punctured)) : C(I,ℝ) :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath
    (intervalPhaseTurns ell) (initialIntervalTurn ell) (initialIntervalTurn_spec ell).symm

theorem intervalTurnLift_lifts (ell : C(I,Punctured)) (t : I) :
    ((intervalTurnLift ell t : ℝ) : Turns)=intervalPhaseTurns ell t :=
  congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_lifts
    (intervalPhaseTurns ell) (initialIntervalTurn ell) (initialIntervalTurn_spec ell).symm) t

/-- Continuous REAL argument in radians, for the SAME original path. -/
def intervalArgument (ell : C(I,Punctured)) : C(I,ℝ) :=
  ⟨fun t=>2*Real.pi*intervalTurnLift ell t,
    continuous_const.mul (intervalTurnLift ell).continuous⟩

theorem intervalArgument_phase (ell : C(I,Punctured)) (t : I) :
    Complex.exp ((intervalArgument ell t : ℂ)*Complex.I)=normalizedValue (ell t) := by
  have h := congrArg circleParameter (intervalTurnLift_lifts ell t)
  rw [circleParameter_coe] at h
  change Circle.exp (2*Real.pi*intervalTurnLift ell t)=
    circleParameter (circleParameter.symm (phase (ell t))) at h
  rw [Homeomorph.apply_symm_apply] at h
  exact congrArg (fun z : Circle=>(z : ℂ)) h

theorem intervalArgumentLiftTarget_holds : intervalArgumentLiftTarget :=
  fun ell=>⟨intervalArgument ell,intervalArgument_phase ell⟩

/-- Any valid argument of a path with the SAME endpoints has an integral
endpoint displacement. No desired integer is supplied. -/
theorem argument_endpoint_integral
    (ell : C(I,Punctured)) (alpha : C(I,ℝ)) (ha : HasIntervalArgument ell alpha)
    (he : ell 1=ell 0) :
    ∃ n : ℤ, alpha 1-alpha 0=2*Real.pi*(n : ℝ) := by
  have hphase : Complex.exp ((alpha 1 : ℂ)*Complex.I)=
      Complex.exp ((alpha 0 : ℂ)*Complex.I) := by rw [ha 1,ha 0,he]
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hphase
  have hreal : alpha 1=alpha 0+(n : ℝ)*(2*Real.pi) := by
    simpa using congrArg Complex.im hn
  exact ⟨n,by linarith⟩

/-- The endpoint phases are literally one when the original endpoints are one. -/
theorem intervalArgument_unit_endpoints (ell : C(I,Punctured))
    (h0 : (ell 0).val=1) (h1 : (ell 1).val=1) :
    Complex.exp ((intervalArgument ell 0 : ℂ)*Complex.I)=1 ∧
    Complex.exp ((intervalArgument ell 1 : ℂ)*Complex.I)=1 := by
  constructor <;> rw [intervalArgument_phase] <;> simp [normalizedValue,h0,h1]

/-- A constructed argument of an EXISTING circle loop computes its actual winding.
The argument may be pasted by the downstream source-excision proof. -/
theorem circle_winding_from_argument (c : C(Circle,Punctured)) (alpha : C(I,ℝ))
    (ha : ∀ t : I, Complex.exp ((alpha t : ℂ)*Complex.I)=
      normalizedValue (c (circleParameter ((t : ℝ) : Turns)))) :
    alpha 1-alpha 0=2*Real.pi*(integerWinding c : ℝ) :=
  (realArgument_independent c alpha ha).trans (realArgument_endpoint c)

/-- Opposite actual argument displacements give opposite actual windings;
no geometry or physical source parameter identification is inferred here. -/
theorem circle_winding_eq_neg_of_displacements
    (c d : C(Circle,Punctured)) (alpha beta : C(I,ℝ))
    (ha : ∀ t : I, Complex.exp ((alpha t : ℂ)*Complex.I)=
      normalizedValue (c (circleParameter ((t : ℝ) : Turns))))
    (hb : ∀ t : I, Complex.exp ((beta t : ℂ)*Complex.I)=
      normalizedValue (d (circleParameter ((t : ℝ) : Turns))))
    (hdisp : alpha 1-alpha 0= -(beta 1-beta 0)) :
    integerWinding c= -integerWinding d := by
  have hc := circle_winding_from_argument c alpha ha
  have hd := circle_winding_from_argument d beta hb
  apply Int.cast_injective (α:=ℝ)
  apply mul_left_cancel₀ (show 2*Real.pi≠0 by positivity)
  rw [Int.cast_neg]
  linarith

end Poincare4D.ActualIntervalArgumentLift
#print axioms Poincare4D.ActualIntervalArgumentLift.intervalArgumentLiftTarget_holds
#print axioms Poincare4D.ActualIntervalArgumentLift.argument_endpoint_integral
#print axioms Poincare4D.ActualIntervalArgumentLift.circle_winding_eq_neg_of_displacements
