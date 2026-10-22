import ClockCore
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology unitInterval
open scoped Classical
namespace Poincare4D.ActualRectangleBoundaryClock
open ActualIntegerFramingObstruction RectangleRadialExcision EndpointFlatTwistStrip
open ActualOriginalBoundaryRatioExcision ActualIntervalArgumentLift

theorem normalized_inclusion (z : Circle) : normalizedValue (phaseInclusion z)=(z:ℂ) :=
  congrArg (fun w:Circle=>(w:ℂ)) (phase_phaseInclusion z)

theorem rectangleClock_winding (τ:ℝ) (h0:0<τ) (h1:τ<1)
    (b:Circle ≃ₜ frontier rectangle) (hb:∀ z,(b z).val=boundaryPoint τ z) :
    integerWinding (phaseInclusion.comp (rectangleClock.comp ⟨b,b.continuous⟩))=1 := by
  let rho : C(frontier rectangle,Punctured) := phaseInclusion.comp rectangleClock
  let ell : C(I,Punctured) := phaseInclusion.comp bottomClock
  have he0 : ell 0=oneP := by
    change phaseInclusion (bottomClock 0)=oneP
    rw [bottomClock_zero]
    rfl
  have he1 : ell 1=oneP := by
    change phaseInclusion (bottomClock 1)=oneP
    rw [bottomClock_one]
    rfl
  have hs (q:frontier rectangle)
      (hq:q.val.re=0 ∨ q.val.re=1 ∨ q.val.im=2) : rho q=oneP := by
    change phaseInclusion (clockValue q)=oneP
    rw [clock_sides q hq]
    rfl
  have hbot (q:frontier rectangle) (hq:q.val.re∈Icc (0:ℝ) 1)
      (hi:q.val.im=0) : rho q=ell ⟨q.val.re,hq⟩ := by
    change phaseInclusion (clockValue q)=phaseInclusion (Circle.exp _)
    rw [clock_bottom q hi]
  let alpha : C(I,ℝ) := {
    toFun := fun t => if (t:ℝ)≤1/2 then 0 else 2*Real.pi*flatTime (rectangleX b t:ℝ)
    continuous_toFun := Continuous.if_le continuous_const
      (continuous_const.mul (flatTime_smooth.continuous.comp
        (continuous_subtype_val.comp (rectangleX_continuous b))))
      continuous_subtype_val continuous_const (by
        intro t ht
        have ht' : t=halfI := Subtype.ext ht
        rw [ht',rectangleX_half τ h0 h1 b hb]
        simp) }
  have halpha (t:I) : Complex.exp ((alpha t:ℂ)*Complex.I)=
      normalizedValue ((rho.comp ⟨b,b.continuous⟩) (sourceCircle t)) := by
    by_cases ht:(t:ℝ)≤1/2
    · change Complex.exp ((↑(if (t:ℝ)≤1/2 then 0 else
        2*Real.pi*flatTime (rectangleX b t:ℝ)):ℂ)*Complex.I)=_
      rw [ite_eq_left ht]
      change Complex.exp ((0:ℂ)*Complex.I)=normalizedValue (rho (b (sourceCircle t)))
      rw [rho_upper τ h0 h1 b hb rho hs _ (sourceCircle_upper t ht)]
      simp [oneP,normalizedValue]
    · change Complex.exp ((↑(if (t:ℝ)≤1/2 then 0 else
        2*Real.pi*flatTime (rectangleX b t:ℝ)):ℂ)*Complex.I)=_
      rw [ite_eq_right ht]
      change _=normalizedValue (rho (b (sourceCircle t)))
      rw [rho_lower τ h0 h1 b hb ell rho he0 he1 hbot hs t (le_of_lt (lt_of_not_ge ht))]
      change _=normalizedValue (phaseInclusion (bottomClock (rectangleX b t)))
      rw [normalized_inclusion]
      rfl
  have hw := circle_winding_from_argument (rho.comp ⟨b,b.continuous⟩) alpha halpha
  have ha0 : alpha 0=0 := by simp [alpha]
  have ha1 : alpha 1=2*Real.pi := by
    change (if ((1:I):ℝ)≤1/2 then 0 else 2*Real.pi*flatTime (rectangleX b 1:ℝ))=_
    rw [ite_eq_right (by norm_num),rectangleX_one τ h0 h1 b hb]
    simp
  rw [ha1,ha0,sub_zero] at hw
  have hw' : (integerWinding (rho.comp ⟨b,b.continuous⟩):ℝ)=1 := by
    nlinarith [Real.pi_pos]
  have hwz : integerWinding (rho.comp ⟨b,b.continuous⟩)=1 := by exact_mod_cast hw'
  exact hwz

theorem rectangleClockTarget_holds : rectangleClockTarget :=
  ⟨rectangleClock,(fun _=>rfl),rectangleClock_winding⟩

#print axioms rectangleClock_winding
#print axioms rectangleClockTarget_holds
end Poincare4D.ActualRectangleBoundaryClock
