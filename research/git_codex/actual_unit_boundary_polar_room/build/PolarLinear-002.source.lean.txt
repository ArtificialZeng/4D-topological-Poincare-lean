import UnitBoundaryPolarTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitBoundaryPolarRoom
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm

lemma polarLinear_left (theta0 : Circle) (q : Four) :
    polarLinearInverse theta0 (polarLinear theta0 q)=q := by
  ext i
  fin_cases i <;> simp [polarLinearInverse,polarLinear,mul_div_cancel_left₀,theta0.coe_ne_zero]

lemma polarLinear_right (theta0 : Circle) (p : ℂ × ℂ) :
    polarLinear theta0 (polarLinearInverse theta0 p)=p := by
  apply Prod.ext
  · change (theta0 : ℂ) * (Complex.I * ((p.1/(theta0 : ℂ)).im : ℂ) -
      (-(p.1/(theta0 : ℂ)).re : ℝ))=p.1
    rw [Complex.ofReal_neg,sub_neg_eq_add,mul_comm Complex.I,add_comm,
      Complex.re_add_im,mul_div_cancel₀ _ theta0.coe_ne_zero]
  · change ((p.2.re : ℂ)+Complex.I*(p.2.im : ℂ))=p.2
    rw [mul_comm Complex.I,Complex.re_add_im]

/-- Genuine CLE with the literal inverse, in the inherited Four order. -/
def polarCLE (theta0 : Circle) : Four ≃L[ℝ] (ℂ × ℂ) :=
  ({ toFun := polarLinear theta0
     invFun := polarLinearInverse theta0
     left_inv := polarLinear_left theta0
     right_inv := polarLinear_right theta0
     map_add' := by
       intro p q
       apply Prod.ext <;> simp [polarLinear,mul_add] <;> ring
     map_smul' := by
       intro r q
       apply Prod.ext <;> simp [polarLinear,Complex.real_smul,Complex.ofReal_mul] <;> ring
   } : Four ≃ₗ[ℝ] (ℂ × ℂ)).toContinuousLinearEquiv

lemma polarCLE_apply (theta0 : Circle) (q : Four) :
    polarCLE theta0 q=polarLinear theta0 q := rfl
lemma polarCLE_inverse (theta0 : Circle) (p : ℂ × ℂ) :
    (polarCLE theta0).symm p=polarLinearInverse theta0 p := rfl
end Poincare4D.ActualUnitBoundaryPolarRoom
#print axioms Poincare4D.ActualUnitBoundaryPolarRoom.polarCLE
