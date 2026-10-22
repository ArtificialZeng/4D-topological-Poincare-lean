import NormalTransition

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNormalTransition

/-- Fully expanded commuting diagram on the same literal normal quotient;
forward and inverse are the actual normal-coordinate formulas. -/
theorem exact_normal_quotient_transition_consumer
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : ℂ →L[ℝ] V) (E F : (ℂ × ℂ) ≃L[ℝ] V)
    (hE : ∀ u,E (u,0)=A u) (hF : ∀ u,F (u,0)=A u) :
    ∃ C : ℂ ≃L[ℝ] ℂ,
      (∀ v,C v=(F.symm (E (0,v))).2) ∧
      (∀ v,C.symm v=(E.symm (F (0,v))).2) ∧
      (∀ q : V ⧸ A.range, trueNormalQuotientEquiv A F hF q=
        C (trueNormalQuotientEquiv A E hE q)) ∧
      (normalCoordinate E).ker=A.range ∧ (normalCoordinate F).ker=A.range := by
  refine ⟨normalChangeEquiv A E F hE hF,?_,?_,?_,
    normalCoordinate_kernel A E hE,normalCoordinate_kernel A F hF⟩
  · intro v
    rfl
  · intro v
    rfl
  · intro q
    exact trueNormalQuotientEquiv_change A E F hE hF q
end Poincare4D.ActualNormalTransition
#print axioms Poincare4D.ActualNormalTransition.exact_normal_quotient_transition_consumer
