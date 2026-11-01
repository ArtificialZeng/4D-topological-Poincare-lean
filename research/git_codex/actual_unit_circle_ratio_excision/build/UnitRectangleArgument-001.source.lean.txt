import UnitRatioExcisionTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCircleRatioExcision
open Set Function Filter Metric Topology unitInterval
open scoped Classical
open ActualIntegerFramingObstruction RectangleRadialExcision
open ActualOriginalBoundaryRatioExcision ActualIntervalArgumentLift

def positiveRectangleArgument (tau : ℝ) (h0 : 0<tau) (h1 : tau<1)
    (b : Circle ≃ₜ frontier rectangle) (hb : ∀ z,(b z).val=boundaryPoint tau z)
    (ell : C(I,Punctured)) : C(I,ℝ) := {
  toFun := fun t=>if (t : ℝ)≤1/2 then intervalArgument ell 0
    else intervalArgument ell (rectangleX b t)
  continuous_toFun := Continuous.if_le continuous_const
    ((intervalArgument ell).continuous.comp (rectangleX_continuous b))
    continuous_subtype_val continuous_const (by
      intro t ht
      have ht' : t=halfI := Subtype.ext ht
      rw [ht',rectangleX_half tau h0 h1 b hb]) }

lemma positiveRectangleArgument_lifts (tau : ℝ) (h0 : 0<tau) (h1 : tau<1)
    (b : Circle ≃ₜ frontier rectangle) (hb : ∀ z,(b z).val=boundaryPoint tau z)
    (ell : C(I,Punctured)) (rho : C(frontier rectangle,Punctured))
    (he0 : ell 0=oneP) (he1 : ell 1=oneP)
    (hbot : ∀ q : frontier rectangle,∀ hq : q.val.re∈Icc (0 : ℝ) 1,
      q.val.im=0 → rho q=ell ⟨q.val.re,hq⟩)
    (hs : ∀ q : frontier rectangle,q.val.re=0 ∨ q.val.re=1 ∨ q.val.im=2 → rho q=oneP)
    (t : I) :
    Complex.exp ((positiveRectangleArgument tau h0 h1 b hb ell t : ℂ)*Complex.I)=
      normalizedValue ((rho.comp ⟨b,b.continuous⟩) (sourceCircle t)) := by
  by_cases ht : (t : ℝ)≤1/2
  · change Complex.exp ((↑(if (t : ℝ)≤1/2 then intervalArgument ell 0
      else intervalArgument ell (rectangleX b t)) : ℂ)*Complex.I)=_
    rw [ite_eq_left ht,intervalArgument_phase,he0]
    change normalizedValue oneP=normalizedValue (rho (b (sourceCircle t)))
    rw [rho_upper tau h0 h1 b hb rho hs _ (sourceCircle_upper t ht)]
  · change Complex.exp ((↑(if (t : ℝ)≤1/2 then intervalArgument ell 0
      else intervalArgument ell (rectangleX b t)) : ℂ)*Complex.I)=_
    rw [ite_eq_right ht,intervalArgument_phase]
    change normalizedValue (ell (rectangleX b t))=normalizedValue (rho (b (sourceCircle t)))
    rw [rho_lower tau h0 h1 b hb ell rho he0 he1 hbot hs t (le_of_lt (lt_of_not_ge ht))]

lemma positiveRectangleArgument_zero (tau : ℝ) (h0 : 0<tau) (h1 : tau<1)
    (b : Circle ≃ₜ frontier rectangle) (hb : ∀ z,(b z).val=boundaryPoint tau z)
    (ell : C(I,Punctured)) : positiveRectangleArgument tau h0 h1 b hb ell 0=intervalArgument ell 0 := by
  change (if ((0 : I) : ℝ)≤1/2 then intervalArgument ell 0 else intervalArgument ell (rectangleX b 0))=_
  rw [ite_eq_left (by norm_num)]

lemma positiveRectangleArgument_one (tau : ℝ) (h0 : 0<tau) (h1 : tau<1)
    (b : Circle ≃ₜ frontier rectangle) (hb : ∀ z,(b z).val=boundaryPoint tau z)
    (ell : C(I,Punctured)) : positiveRectangleArgument tau h0 h1 b hb ell 1=intervalArgument ell 1 := by
  change (if ((1 : I) : ℝ)≤1/2 then intervalArgument ell 0 else intervalArgument ell (rectangleX b 1))=_
  rw [ite_eq_right (by norm_num),rectangleX_one tau h0 h1 b hb]
end Poincare4D.ActualUnitCircleRatioExcision
#print axioms Poincare4D.ActualUnitCircleRatioExcision.positiveRectangleArgument_lifts
