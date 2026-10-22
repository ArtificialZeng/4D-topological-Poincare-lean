import BottomRatioTarget
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology unitInterval
open scoped Classical
namespace Poincare4D.ActualOriginalBoundaryRatioExcision
open ActualIntegerFramingObstruction RectangleRadialExcision RectangleExcisionTakeover
open ActualTwistWholeBoundaryIndex ActualWhitneyCircle

def sourceCircle (t : I) : Circle := circleParameter ((t : ℝ) : Turns)
theorem sourceCircle_continuous : Continuous sourceCircle :=
  circleParameter.continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val)

theorem sourceCircle_re (t : I) : (sourceCircle t : ℂ).re=Real.cos (2*Real.pi*(t:ℝ)) := by
  simp only [sourceCircle,circleParameter_coe,Circle.coe_exp]
  rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,neg_zero,add_zero]
theorem sourceCircle_im (t : I) : (sourceCircle t : ℂ).im=Real.sin (2*Real.pi*(t:ℝ)) := by
  simp only [sourceCircle,circleParameter_coe,Circle.coe_exp]
  rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  simp only [Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_im,zero_add]

theorem sourceCircle_upper (t : I) (ht : (t:ℝ)≤1/2) : 0≤(sourceCircle t:ℂ).im := by
  rw [sourceCircle_im]
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · exact mul_nonneg (by positivity) t.property.1
  · nlinarith [Real.pi_pos,t.property.1]

theorem sourceCircle_lower (t : I) (ht : 1/2≤(t:ℝ)) : (sourceCircle t:ℂ).im≤0 := by
  rw [sourceCircle_im]
  have h : 0≤Real.sin (2*Real.pi*(1-(t:ℝ))) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact mul_nonneg (by positivity) (sub_nonneg.mpr t.property.2)
    · nlinarith [Real.pi_pos]
  rw [show 2*Real.pi*(1-(t:ℝ))=2*Real.pi-2*Real.pi*(t:ℝ) by ring,
    Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi] at h
  simpa using h

@[simp] theorem sourceCircle_zero : sourceCircle 0=1 := by simp [sourceCircle]
@[simp] theorem sourceCircle_one : sourceCircle 1=1 := by
  simp only [sourceCircle,circleParameter_coe]
  change Circle.exp (2*Real.pi*1)=1
  rw [mul_one,Circle.exp_two_pi]

theorem frontier_rectangle_mem (q : frontier rectangle) : q.val∈rectangle := by
  simpa only [rectangle_closed.closure_eq] using q.property.1

theorem frontier_rectangle_sides (q : frontier rectangle) :
    q.val.re=0 ∨ q.val.re=1 ∨ q.val.im=0 ∨ q.val.im=2 := by
  have h := frontier_rectangle_mem q
  by_contra hn
  push Not at hn
  exact q.property.2 (rectangle_strict_interior
    (lt_of_le_of_ne h.1 (Ne.symm hn.1)) (lt_of_le_of_ne h.2.1 hn.2.1)
    (lt_of_le_of_ne h.2.2.1 (Ne.symm hn.2.2.1))
    (lt_of_le_of_ne h.2.2.2 hn.2.2.2))

def rectangleX (b : Circle ≃ₜ frontier rectangle) (t : I) : I :=
  ⟨(b (sourceCircle t)).val.re,(frontier_rectangle_mem _).1,
    (frontier_rectangle_mem _).2.1⟩

theorem rectangleX_continuous (b : Circle ≃ₜ frontier rectangle) : Continuous (rectangleX b) := by
  apply Continuous.subtype_mk
  exact Complex.continuous_re.comp (continuous_subtype_val.comp
    (b.continuous.comp sourceCircle_continuous))

theorem boundary_im (τ : ℝ) (b : Circle ≃ₜ frontier rectangle)
    (hb : ∀ z, (b z).val=boundaryPoint τ z) (z : Circle) :
    (b z).val.im=1/4+radius τ z*(z:ℂ).im := by
  rw [hb]
  simp [boundaryPoint,RectangleRadialExcision.center]

theorem boundary_re (τ : ℝ) (b : Circle ≃ₜ frontier rectangle)
    (hb : ∀ z, (b z).val=boundaryPoint τ z) (z : Circle) :
    (b z).val.re=τ+radius τ z*(z:ℂ).re := by
  rw [hb]
  simp [boundaryPoint,RectangleRadialExcision.center]

end Poincare4D.ActualOriginalBoundaryRatioExcision
