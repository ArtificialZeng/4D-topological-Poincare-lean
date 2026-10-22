import CircleLiftWinding
import PuncturedPhase

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace unitInterval
open scoped Classical
namespace Poincare4D.ActualIntegerFramingObstruction

@[simp] theorem circleParameter_zero : circleParameter 0=1 := by
  rw [circleParameter,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_zero]

theorem circleParameter_coe (t : ℝ) : circleParameter (t : Turns)=Circle.exp (2*Real.pi*t) := by
  rw [circleParameter,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
  simp

def circleParameterMap : C(Turns,Circle) := ⟨circleParameter,circleParameter.continuous⟩
def circleParameterInverse : C(Circle,Turns) := ⟨circleParameter.symm,circleParameter.symm.continuous⟩

/-- Conjugate the normalized original loop by the true source/target circle homeomorphism. -/
def phaseTurns (c : C(Circle,Punctured)) : C(Turns,Turns) :=
  circleParameterInverse.comp ((phase.comp c).comp circleParameterMap)

theorem punctured_null_iff_turns (c : C(Circle,Punctured)) :
    c.Nullhomotopic ↔ (phaseTurns c).Nullhomotopic := by
  rw [punctured_null_iff_phase]
  constructor
  · intro hc
    exact (hc.comp_left circleParameterMap).comp_right circleParameterInverse
  · intro hg
    have h := (hg.comp_left circleParameterInverse).comp_right circleParameterMap
    convert! h using 1
    ext z
    simp [phaseTurns,circleParameterMap,circleParameterInverse]

/-- REAL argument, measured in radians; the chosen initial argument need not be zero. -/
def realArgument (c : C(Circle,Punctured)) : C(I,ℝ) :=
  ⟨fun t=>2*Real.pi*turnLift (phaseTurns c) t,continuous_const.mul (turnLift (phaseTurns c)).continuous⟩

def integerWinding (c : C(Circle,Punctured)) : ℤ := turnWinding (phaseTurns c)

theorem realArgument_phase (c : C(Circle,Punctured)) (t : I) :
    Complex.exp ((realArgument c t : ℂ)*Complex.I)=
      normalizedValue (c (circleParameter ((t : ℝ) : Turns))) := by
  have h := congrArg circleParameter (turnLift_lifts (phaseTurns c) t)
  rw [circleParameter_coe] at h
  change Circle.exp (2*Real.pi*turnLift (phaseTurns c) t)=
    circleParameter (circleParameter.symm (phase (c (circleParameter ((t : ℝ) : Turns))))) at h
  rw [Homeomorph.apply_symm_apply] at h
  exact congrArg (fun z : Circle=>(z : ℂ)) h

theorem realArgument_endpoint (c : C(Circle,Punctured)) :
    realArgument c 1-realArgument c 0=2*Real.pi*(integerWinding c : ℝ) := by
  change 2*Real.pi*turnLift (phaseTurns c) 1-2*Real.pi*turnLift (phaseTurns c) 0=_
  rw [←mul_sub,turnWinding_endpoint]
  rfl

/-- Any other real argument of the same ORIGINAL normalized loop has the same displacement. -/
theorem realArgument_independent (c : C(Circle,Punctured)) (f : C(I,ℝ))
    (hf : ∀ t : I,Complex.exp ((f t : ℂ)*Complex.I)=
      normalizedValue (c (circleParameter ((t : ℝ) : Turns)))) :
    f 1-f 0=realArgument c 1-realArgument c 0 := by
  have hpi : 2*Real.pi≠0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  let F : C(I,ℝ) := ⟨fun t=>f t/(2*Real.pi),f.continuous.div_const _⟩
  have hF : ∀ t : I,((F t : ℝ) : Turns)=phaseTurns c ((t : ℝ) : Turns) := by
    intro t
    apply circleParameter.injective
    rw [circleParameter_coe]
    have he : 2*Real.pi*(f t/(2*Real.pi))=f t := by field_simp
    change Circle.exp (2*Real.pi*(f t/(2*Real.pi)))=
      circleParameter (circleParameter.symm (phase (c (circleParameter ((t : ℝ) : Turns)))))
    rw [he,Homeomorph.apply_symm_apply]
    apply Subtype.ext
    exact hf t
  have H := turnLift_independent (phaseTurns c) F hF
  change f 1/(2*Real.pi)-f 0/(2*Real.pi)=_ at H
  have hdiv : (f 1-f 0)/(2*Real.pi)=turnLift (phaseTurns c) 1-turnLift (phaseTurns c) 0 := by
    simpa only [sub_div] using H
  have hmul := (div_eq_iff hpi).mp hdiv
  change f 1-f 0=2*Real.pi*turnLift (phaseTurns c) 1-2*Real.pi*turnLift (phaseTurns c) 0
  linarith

theorem integerWinding_null_iff (c : C(Circle,Punctured)) :
    c.Nullhomotopic ↔ integerWinding c=0 :=
  (punctured_null_iff_turns c).trans (turnLoop_null_iff (phaseTurns c))

theorem integerLoopTarget_holds : integerLoopTarget := by
  intro c
  refine ⟨{
    argument:=realArgument c
    value:=integerWinding c
    lift_phase:=realArgument_phase c
    basepoint_phase:=?_
    endpoint:=realArgument_endpoint c
    constant_independent:=?_
    lift_independent:=realArgument_independent c
    null_iff:=integerWinding_null_iff c }⟩
  · simpa only [turns_I0,circleParameter_zero] using realArgument_phase c (0 : I)
  · intro a
    have h := realArgument_endpoint c
    linarith

end Poincare4D.ActualIntegerFramingObstruction
