import BoundaryGeometry
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology unitInterval
open scoped Classical
namespace Poincare4D.ActualOriginalBoundaryRatioExcision
open ActualIntegerFramingObstruction RectangleRadialExcision RectangleExcisionTakeover
open ActualTwistWholeBoundaryIndex ActualWhitneyCircle

def halfI : I := ⟨1/2,by norm_num,by norm_num⟩
@[simp] theorem halfI_coe : (halfI:ℝ)=1/2 := rfl
@[simp] theorem sourceCircle_half_re : (sourceCircle halfI:ℂ).re= -1 := by
  rw [sourceCircle_re,halfI_coe,show 2*Real.pi*(1/2)=Real.pi by ring,Real.cos_pi]
@[simp] theorem sourceCircle_half_im : (sourceCircle halfI:ℂ).im=0 := by
  rw [sourceCircle_im,halfI_coe,show 2*Real.pi*(1/2)=Real.pi by ring,Real.sin_pi]

theorem rectangleX_zero (τ : ℝ) (h0 : 0<τ) (h1 : τ<1)
    (b : Circle ≃ₜ frontier rectangle) (hb : ∀ z,(b z).val=boundaryPoint τ z) :
    rectangleX b 0=1 := by
  have hi := boundary_im τ b hb (sourceCircle 0)
  have hr := boundary_re τ b hb (sourceCircle 0)
  have hp := radius_pos (scalarInput_produced τ h0 h1) (sourceCircle 0)
  simp only [sourceCircle_zero, Circle.coe_one, Complex.one_im, Complex.one_re,
    mul_zero,add_zero,mul_one] at hi hr
  have hs := frontier_rectangle_sides (b (sourceCircle 0))
  apply Subtype.ext
  change (b (sourceCircle 0)).val.re=1
  rcases hs with hs|hs|hs|hs
  · simp only [sourceCircle_zero] at *
    linarith
  · exact hs
  · rw [sourceCircle_zero] at *; linarith
  · rw [sourceCircle_zero] at *; linarith

theorem rectangleX_half (τ : ℝ) (h0 : 0<τ) (h1 : τ<1)
    (b : Circle ≃ₜ frontier rectangle) (hb : ∀ z,(b z).val=boundaryPoint τ z) :
    rectangleX b halfI=0 := by
  have hi := boundary_im τ b hb (sourceCircle halfI)
  have hr := boundary_re τ b hb (sourceCircle halfI)
  have hp := radius_pos (scalarInput_produced τ h0 h1) (sourceCircle halfI)
  rw [sourceCircle_half_im,mul_zero,add_zero] at hi
  rw [sourceCircle_half_re,mul_neg_one] at hr
  have hs := frontier_rectangle_sides (b (sourceCircle halfI))
  apply Subtype.ext
  change (b (sourceCircle halfI)).val.re=0
  rcases hs with hs|hs|hs|hs
  · exact hs
  · linarith
  · linarith
  · linarith

theorem rectangleX_one (τ : ℝ) (h0 : 0<τ) (h1 : τ<1)
    (b : Circle ≃ₜ frontier rectangle) (hb : ∀ z,(b z).val=boundaryPoint τ z) :
    rectangleX b 1=1 := by
  have h := rectangleX_zero τ h0 h1 b hb
  simpa only [rectangleX,sourceCircle_zero,sourceCircle_one] using h

theorem rho_upper (τ : ℝ) (h0 : 0<τ) (h1 : τ<1)
    (b : Circle ≃ₜ frontier rectangle) (hb : ∀ z,(b z).val=boundaryPoint τ z)
    (rho : C(frontier rectangle,Punctured))
    (hs : ∀ q : frontier rectangle,
      q.val.re=0 ∨ q.val.re=1 ∨ q.val.im=2 → rho q=oneP)
    (z : Circle) (hz : 0≤(z:ℂ).im) : rho (b z)=oneP := by
  have hp := radius_pos (scalarInput_produced τ h0 h1) z
  have hi := boundary_im τ b hb z
  have hn : (b z).val.im≠0 := by nlinarith [mul_nonneg hp.le hz]
  apply hs
  rcases frontier_rectangle_sides (b z) with h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact (hn h).elim
  · exact Or.inr (Or.inr h)

theorem rho_lower (τ : ℝ) (h0 : 0<τ) (h1 : τ<1)
    (b : Circle ≃ₜ frontier rectangle) (hb : ∀ z,(b z).val=boundaryPoint τ z)
    (ell : C(I,Punctured)) (rho : C(frontier rectangle,Punctured))
    (he0 : ell 0=oneP) (he1 : ell 1=oneP)
    (hbot : ∀ q : frontier rectangle, ∀ hq : q.val.re∈Icc (0:ℝ) 1,
      q.val.im=0 → rho q=ell ⟨q.val.re,hq⟩)
    (hs : ∀ q : frontier rectangle,
      q.val.re=0 ∨ q.val.re=1 ∨ q.val.im=2 → rho q=oneP)
    (t : I) (ht : 1/2≤(t:ℝ)) : rho (b (sourceCircle t))=ell (rectangleX b t) := by
  have hp := radius_pos (scalarInput_produced τ h0 h1) (sourceCircle t)
  have hi := boundary_im τ b hb (sourceCircle t)
  have hz := sourceCircle_lower t ht
  have hn : (b (sourceCircle t)).val.im≠2 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le hz]
  rcases frontier_rectangle_sides (b (sourceCircle t)) with h|h|h|h
  · rw [hs _ (Or.inl h), show rectangleX b t=0 from Subtype.ext h,he0]
  · rw [hs _ (Or.inr (Or.inl h)),show rectangleX b t=1 from Subtype.ext h,he1]
  · exact hbot _ _ h
  · exact (hn h).elim
end Poincare4D.ActualOriginalBoundaryRatioExcision
