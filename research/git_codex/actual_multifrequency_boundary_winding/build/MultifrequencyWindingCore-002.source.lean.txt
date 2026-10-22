import ReadingLoop
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology unitInterval
open scoped Classical
namespace Poincare4D.ActualMultifrequencyBoundaryWinding
open ActualIntegerFramingObstruction ActualWindingSourcePower
open ActualIntegerFrequencyQuotient ActualIntegerFrequencyTwistPatch EndpointFlatTwistStrip

/-- A literal half-turn of the inverse-circle loop; its multiplier never vanishes. -/
def halfTurnHomotopy : (standardTwist (-1)).Homotopy negConjugateLoop where
  toFun p := ⟨(Circle.exp (Real.pi*(p.1 : ℝ)) : ℂ)*((standardTwist (-1) p.2 : Punctured) : ℂ),
    mul_ne_zero (Circle.coe_ne_zero _) (standardTwist (-1) p.2).2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hrot : Continuous (fun p : I×Circle => (Circle.exp (Real.pi*(p.1 : ℝ)) : ℂ)) := by fun_prop
    exact hrot.mul ((continuous_subtype_val.comp (standardTwist (-1)).continuous).comp continuous_snd)
  map_zero_left z := by apply Subtype.ext; simp
  map_one_left z := by
    apply Subtype.ext
    rw [negConjugate_value]
    have hπ : (Circle.exp Real.pi : ℂ)= -1 := by
      rw [Circle.coe_exp,Complex.exp_pi_mul_I]
    have hz : ((standardTwist (-1) z : Punctured) : ℂ)=starRingEnd ℂ (z : ℂ) := by
      change ((z^(-1 : ℤ) : Circle) : ℂ)=_
      rw [zpow_neg_one,Circle.coe_inv_eq_conj]
    simp only [Set.Icc.coe_one,mul_one,hπ,hz,neg_one_mul]

theorem Rcircle_winding : integerWinding Rcircle = -1 := by
  have h₁ := integerWinding_homotopy ⟨readingHomotopy.trans stretchHomotopy⟩
  have h₂ := integerWinding_homotopy ⟨halfTurnHomotopy⟩
  exact h₁.trans (h₂.symm.trans (integerWinding_standardTwist (-1)))

theorem Rcircle_power_winding (m : ℤ) : integerWinding (Rcircle.comp (sourcePower m)) = -m := by
  rw [sourcePowerTarget_holds,Rcircle_winding]
  ring

theorem clock_power (m : ℤ) (u : ℝ) :
    (Circle.exp (2*Real.pi*flatTime u))^m = Circle.exp (angle_m m u) := by
  rw [←Circle.exp_intCast_mul]
  congr 1
  unfold angle_m
  ring

theorem Rcircle_bottomReading (m : ℤ) (u : ℝ) :
    (Rcircle ((Circle.exp (2*Real.pi*flatTime u))^m) : ℂ) = bottomReading m u := by
  rw [clock_power]
  change reading (Circle.exp (angle_m m u)) = _
  simp [reading,denominator,radius,bottomReading,bottomDenominator,bottomLength,
    Circle.coe_exp,Complex.exp_mul_I,←Complex.ofReal_sin,←Complex.ofReal_cos]

theorem multifrequencyBoundaryWindingTarget_holds : multifrequencyBoundaryWindingTarget :=
  ⟨fun z => ⟨denominator_pos z,reading_ne_zero z⟩,reading_continuous,
    Rcircle,fun _ => rfl,Rcircle_winding,Rcircle_power_winding,Rcircle_bottomReading⟩

#print axioms multifrequencyBoundaryWindingTarget_holds
end Poincare4D.ActualMultifrequencyBoundaryWinding
