import NormalTransitionConsumer

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSameCapBoundaryFrame
open Poincare4D.ActualNormalTransition
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def literalNormalBasis (A : ℂ →L[ℝ] V) (E : (ℂ × ℂ) ≃L[ℝ] V)
    (hE : ∀ z : ℂ, E (z,0)=A z) : Module.Basis (Fin 2) ℝ (V ⧸ A.range) :=
  Complex.basisOneI.map (trueNormalQuotientEquiv A E hE).symm

theorem literalNormalBasis_apply (A : ℂ →L[ℝ] V) (E : (ℂ × ℂ) ≃L[ℝ] V)
    (hE : ∀ z : ℂ, E (z,0)=A z) (i : Fin 2) :
    literalNormalBasis A E hE i = Submodule.Quotient.mk (E (0,Complex.basisOneI i)) := by
  let q := trueNormalQuotientEquiv A E hE
  change q.symm (Complex.basisOneI i) = _
  apply q.injective
  rw [q.apply_symm_apply]
  change Complex.basisOneI i = (E.symm (E (0,Complex.basisOneI i))).2
  rw [E.symm_apply_apply]

end Poincare4D.ActualOriginalSameCapBoundaryFrame
#print axioms Poincare4D.ActualOriginalSameCapBoundaryFrame.literalNormalBasis_apply
