import NormalQuotientCoordinates

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualNormalQuotientCoordinates
open ActualNormalTransition

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Expanded raw consumer with the actual canonical quotient topology, literal
forward and inverse formulas, and the continuous open quotient projection. -/
theorem exact_canonical_quotient_coordinates_consumer (A : ℂ →L[ℝ] V)
    (E : (ℂ × ℂ) ≃L[ℝ] V) (hE : ∀ u, E (u, 0) = A u) :
    ∃ Q : (V ⧸ A.range) ≃L[ℝ] ℂ,
      Q.toLinearEquiv = trueNormalQuotientEquiv A E hE ∧
      (∀ v : V, Q (Submodule.Quotient.mk v) = (E.symm v).2) ∧
      (∀ w : ℂ, Q.symm w = Submodule.Quotient.mk (E (0, w))) ∧
      Continuous (fun v : V => (Submodule.Quotient.mk v : V ⧸ A.range)) ∧
      IsOpenMap (fun v : V => (Submodule.Quotient.mk v : V ⧸ A.range)) := by
  exact ⟨canonicalNormalQuotientEquiv A E hE, rfl,
    canonicalNormalQuotientEquiv_mk A E hE,
    canonicalNormalQuotientEquiv_symm_apply A E hE,
    quotientProjection_continuous A, quotientProjection_isOpenMap A⟩

/-- Expanded actual coordinate transition and its inverse, on the same literal
normal quotient, without any independent transition or continuity input. -/
theorem exact_canonical_quotient_transition_consumer (A : ℂ →L[ℝ] V)
    (E F : (ℂ × ℂ) ≃L[ℝ] V) (hE : ∀ u, E (u, 0) = A u)
    (hF : ∀ u, F (u, 0) = A u) :
    ∃ QE QF : (V ⧸ A.range) ≃L[ℝ] ℂ,
      QE.toLinearEquiv = trueNormalQuotientEquiv A E hE ∧
      QF.toLinearEquiv = trueNormalQuotientEquiv A F hF ∧
      (∀ q, QF q = normalChangeEquiv A E F hE hF (QE q)) ∧
      QE.symm.trans QF = normalChangeEquiv A E F hE hF ∧
      (∀ w, QE.symm.trans QF w = (F.symm (E (0, w))).2) ∧
      (∀ w, (QE.symm.trans QF).symm w = (E.symm (F (0, w))).2) := by
  refine ⟨canonicalNormalQuotientEquiv A E hE, canonicalNormalQuotientEquiv A F hF,
    rfl, rfl, canonicalNormalQuotientEquiv_change A E F hE hF,
    canonicalNormalQuotientEquiv_transition A E F hE hF, ?_, ?_⟩
  · intro w
    rw [canonicalNormalQuotientEquiv_transition]
    rfl
  · intro w
    rw [canonicalNormalQuotientEquiv_transition]
    rfl

/-- The actual cocycle is a continuous linear equivalence equality. -/
theorem exact_canonical_transition_cocycle_consumer (A : ℂ →L[ℝ] V)
    (E F G : (ℂ × ℂ) ≃L[ℝ] V) (hE : ∀ u, E (u, 0) = A u)
    (hF : ∀ u, F (u, 0) = A u) (hG : ∀ u, G (u, 0) = A u) :
    ((canonicalNormalQuotientEquiv A E hE).symm.trans
        (canonicalNormalQuotientEquiv A F hF)).trans
      ((canonicalNormalQuotientEquiv A F hF).symm.trans
        (canonicalNormalQuotientEquiv A G hG)) =
      (canonicalNormalQuotientEquiv A E hE).symm.trans
        (canonicalNormalQuotientEquiv A G hG) := by
  simp only [canonicalNormalQuotientEquiv_transition]
  exact normalChangeEquiv_cocycle A E F G hE hF hG

end Poincare4D.ActualNormalQuotientCoordinates
