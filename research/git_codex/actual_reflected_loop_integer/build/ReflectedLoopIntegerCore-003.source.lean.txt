import ReflectedLoopIntegerTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualReflectedLoopInteger
open Set Function Metric Topology unitInterval
open ActualIntegerFramingObstruction ActualRoundMarkerPullback

/-- Reversal is at the true original unit-circle parameter, modulo its period. -/
theorem circleParameter_reverse (t : I) :
    circleParameter (((unitInterval.symm t : I) : ℝ) : Turns)=
      conjugateCircle (circleParameter ((t : ℝ) : Turns)) := by
  rw [unitInterval.coe_symm_eq,circleParameter_coe,circleParameter_coe,
    mul_sub,mul_one,Circle.exp_sub,Circle.exp_two_pi,one_div]
  apply Subtype.ext
  exact Circle.coe_inv_eq_conj _

theorem normalized_reflected (c : C(Circle,Punctured)) (u : Circle) :
    normalizedValue (reflectedNormalizedLoop c u)=
      star (normalizedValue (c (conjugateCircle u))) := by
  have hn : ‖normalizedValue (c (conjugateCircle u))‖=1 :=
    Circle.norm_coe (phase (c (conjugateCircle u)))
  change star (normalizedValue (c (conjugateCircle u))) /
    (‖star (normalizedValue (c (conjugateCircle u)))‖ : ℂ)=_
  rw [norm_star,hn]
  simp

/-- The actual lifted argument retains its original initial phase. The target
conjugation contributes minus and the original source conjugation reverses time. -/
def reflectedArgument {c : C(Circle,Punctured)} (D : IntegerLoopData c) : C(I,ℝ) :=
  ⟨fun t => -D.argument (unitInterval.symm t),
    (D.argument.continuous.comp unitInterval.continuous_symm).neg⟩

theorem exp_negative_argument (a : ℝ) :
    Complex.exp (((-a : ℝ) : ℂ)*Complex.I)=
      star (Complex.exp ((a : ℂ)*Complex.I)) := by
  change Complex.exp (((-a : ℝ) : ℂ)*Complex.I)=
    (starRingEnd ℂ) (Complex.exp ((a : ℂ)*Complex.I))
  rw [← Complex.exp_conj]
  congr 1
  simp

theorem reflectedArgument_phase {c : C(Circle,Punctured)} (D : IntegerLoopData c)
    (t : I) : Complex.exp ((reflectedArgument D t : ℂ)*Complex.I)=
      normalizedValue (reflectedNormalizedLoop c (circleParameter ((t : ℝ) : Turns))) := by
  rw [normalized_reflected]
  change Complex.exp (((-D.argument (unitInterval.symm t) : ℝ) : ℂ)*Complex.I)=_
  rw [exp_negative_argument,D.lift_phase,circleParameter_reverse]

theorem reflectedArgument_endpoint {c : C(Circle,Punctured)} (D : IntegerLoopData c) :
    reflectedArgument D 1-reflectedArgument D 0=D.argument 1-D.argument 0 := by
  change -D.argument (unitInterval.symm 1)-(-D.argument (unitInterval.symm 0))=_
  rw [unitInterval.symm_one,unitInterval.symm_zero]
  ring

/-- Any genuine lift package for the literal source marker has the SAME integer.
Both sign reversals survive in the proof; neither is mistaken for vanishing. -/
theorem reflected_value {c : C(Circle,Punctured)} (D : IntegerLoopData c)
    (E : IntegerLoopData (reflectedNormalizedLoop c)) : E.value=D.value := by
  have hDisp := E.lift_independent (reflectedArgument D) (reflectedArgument_phase D)
  have hMul : (2*Real.pi)*(E.value : ℝ)=(2*Real.pi)*(D.value : ℝ) :=
    E.endpoint.symm.trans (hDisp.symm.trans ((reflectedArgument_endpoint D).trans D.endpoint))
  apply Int.cast_injective (α := ℝ)
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero) hMul

theorem loopData_value_eq_integerWinding (c : C(Circle,Punctured)) (D : IntegerLoopData c) :
    D.value=integerWinding c := by
  have hDisp := D.lift_independent (realArgument c) (realArgument_phase c)
  have hMul : (2*Real.pi)*(integerWinding c : ℝ)=(2*Real.pi)*(D.value : ℝ) :=
    (realArgument_endpoint c).symm.trans (hDisp.trans D.endpoint)
  apply Int.cast_injective (α := ℝ)
  exact (mul_left_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero) hMul).symm

/-- The canonical covering-lift integer also agrees, independently of either
package's initial additive lift constant. -/
theorem integerWinding_reflected (c : C(Circle,Punctured)) :
    integerWinding (reflectedNormalizedLoop c)=integerWinding c := by
  obtain ⟨D⟩ := integerLoopTarget_holds c
  obtain ⟨E⟩ := integerLoopTarget_holds (reflectedNormalizedLoop c)
  exact (loopData_value_eq_integerWinding _ E).symm.trans
    ((reflected_value D E).trans (loopData_value_eq_integerWinding c D))

end Poincare4D.ActualReflectedLoopInteger
#print axioms Poincare4D.ActualReflectedLoopInteger.reflected_value
#print axioms Poincare4D.ActualReflectedLoopInteger.integerWinding_reflected
