import NormalQuotientCoordinatesTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000

namespace Poincare4D.ActualNormalQuotientCoordinates
open ActualNormalTransition

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The canonical quotient projection, with no topology replaced. -/
theorem quotientProjection_continuous (A : ℂ →L[ℝ] V) :
    Continuous (fun v : V => (Submodule.Quotient.mk v : V ⧸ A.range)) :=
  A.range.mkQL.continuous

theorem quotientProjection_isOpenMap (A : ℂ →L[ℝ] V) :
    IsOpenMap (fun v : V => (Submodule.Quotient.mk v : V ⧸ A.range)) :=
  A.range.isOpenQuotientMap_mkQL.isOpenMap

/-- The inverse of the existing algebraic quotient coordinates is the actual
normal column followed by the canonical quotient projection. -/
theorem trueNormalQuotientEquiv_symm_apply (A : ℂ →L[ℝ] V)
    (E : (ℂ × ℂ) ≃L[ℝ] V) (hE : ∀ u, E (u, 0) = A u) (w : ℂ) :
    (trueNormalQuotientEquiv A E hE).symm w = Submodule.Quotient.mk (E (0, w)) := by
  apply (trueNormalQuotientEquiv A E hE).injective
  rw [LinearEquiv.apply_symm_apply, trueNormalQuotientEquiv_mk,
    normalCoordinate_apply, E.symm_apply_apply]

/-- Continuity descends through the actual canonical quotient map. -/
theorem trueNormalQuotientEquiv_continuous (A : ℂ →L[ℝ] V)
    (E : (ℂ × ℂ) ≃L[ℝ] V) (hE : ∀ u, E (u, 0) = A u) :
    Continuous (trueNormalQuotientEquiv A E hE) := by
  apply A.range.isQuotientMap_mkQL.continuous_iff.mpr
  have hf : (trueNormalQuotientEquiv A E hE : (V ⧸ A.range) → ℂ) ∘ A.range.mkQL =
      normalCoordinate E := by
    funext v
    exact trueNormalQuotientEquiv_mk A E hE v
  rw [hf]
  exact (normalCoordinate E).continuous

/-- Inverse continuity is the continuity of the actual normal-column lift. -/
theorem trueNormalQuotientEquiv_symm_continuous (A : ℂ →L[ℝ] V)
    (E : (ℂ × ℂ) ≃L[ℝ] V) (hE : ∀ u, E (u, 0) = A u) :
    Continuous (trueNormalQuotientEquiv A E hE).symm := by
  have hf : ((trueNormalQuotientEquiv A E hE).symm : ℂ → V ⧸ A.range) =
      A.range.mkQL ∘ normalColumn E := by
    funext w
    exact trueNormalQuotientEquiv_symm_apply A E hE w
  rw [hf]
  exact A.range.mkQL.continuous.comp (normalColumn E).continuous

/-- Actual continuous linear coordinates on the literal canonically topologized
normal quotient. Its underlying linear equivalence is the existing algebraic one. -/
def canonicalNormalQuotientEquiv (A : ℂ →L[ℝ] V)
    (E : (ℂ × ℂ) ≃L[ℝ] V) (hE : ∀ u, E (u, 0) = A u) :
    (V ⧸ A.range) ≃L[ℝ] ℂ where
  toLinearEquiv := trueNormalQuotientEquiv A E hE
  continuous_toFun := trueNormalQuotientEquiv_continuous A E hE
  continuous_invFun := trueNormalQuotientEquiv_symm_continuous A E hE

@[simp] theorem canonicalNormalQuotientEquiv_toLinearEquiv (A : ℂ →L[ℝ] V)
    (E : (ℂ × ℂ) ≃L[ℝ] V) (hE : ∀ u, E (u, 0) = A u) :
    (canonicalNormalQuotientEquiv A E hE).toLinearEquiv = trueNormalQuotientEquiv A E hE := rfl

@[simp] theorem canonicalNormalQuotientEquiv_mk (A : ℂ →L[ℝ] V)
    (E : (ℂ × ℂ) ≃L[ℝ] V) (hE : ∀ u, E (u, 0) = A u) (v : V) :
    canonicalNormalQuotientEquiv A E hE (Submodule.Quotient.mk v) = (E.symm v).2 := rfl

@[simp] theorem canonicalNormalQuotientEquiv_symm_apply (A : ℂ →L[ℝ] V)
    (E : (ℂ × ℂ) ≃L[ℝ] V) (hE : ∀ u, E (u, 0) = A u) (w : ℂ) :
    (canonicalNormalQuotientEquiv A E hE).symm w = Submodule.Quotient.mk (E (0, w)) :=
  trueNormalQuotientEquiv_symm_apply A E hE w

/-- The canonical quotient coordinates have exactly the already-proved actual
normal-coordinate transition; no independent transition certificate is assumed. -/
theorem canonicalNormalQuotientEquiv_transition (A : ℂ →L[ℝ] V)
    (E F : (ℂ × ℂ) ≃L[ℝ] V) (hE : ∀ u, E (u, 0) = A u)
    (hF : ∀ u, F (u, 0) = A u) :
    (canonicalNormalQuotientEquiv A E hE).symm.trans
      (canonicalNormalQuotientEquiv A F hF) = normalChangeEquiv A E F hE hF := by
  apply ContinuousLinearEquiv.ext
  funext w
  change canonicalNormalQuotientEquiv A F hF
    ((canonicalNormalQuotientEquiv A E hE).symm w) = normalChangeEquiv A E F hE hF w
  rw [canonicalNormalQuotientEquiv_symm_apply, canonicalNormalQuotientEquiv_mk]
  rfl

/-- Commutes on every actual class, using the existing root algebraic theorem. -/
theorem canonicalNormalQuotientEquiv_change (A : ℂ →L[ℝ] V)
    (E F : (ℂ × ℂ) ≃L[ℝ] V) (hE : ∀ u, E (u, 0) = A u)
    (hF : ∀ u, F (u, 0) = A u) (q : V ⧸ A.range) :
    canonicalNormalQuotientEquiv A F hF q =
      normalChangeEquiv A E F hE hF (canonicalNormalQuotientEquiv A E hE q) :=
  trueNormalQuotientEquiv_change A E F hE hF q

/-- The literal reverse transition is the inverse continuous linear equivalence. -/
theorem normalChangeEquiv_symm (A : ℂ →L[ℝ] V)
    (E F : (ℂ × ℂ) ≃L[ℝ] V) (hE : ∀ u, E (u, 0) = A u)
    (hF : ∀ u, F (u, 0) = A u) :
    (normalChangeEquiv A E F hE hF).symm = normalChangeEquiv A F E hF hE := by
  apply ContinuousLinearEquiv.ext
  rfl

/-- Continuous-linear cocycle equality is a direct reuse of root's actual
normalChange cocycle, rather than a new atlas assumption. -/
theorem normalChangeEquiv_cocycle (A : ℂ →L[ℝ] V)
    (E F G : (ℂ × ℂ) ≃L[ℝ] V) (hE : ∀ u, E (u, 0) = A u)
    (hF : ∀ u, F (u, 0) = A u) (hG : ∀ u, G (u, 0) = A u) :
    (normalChangeEquiv A E F hE hF).trans (normalChangeEquiv A F G hF hG) =
      normalChangeEquiv A E G hE hG := by
  apply ContinuousLinearEquiv.ext
  funext w
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L w) (normalChange_cocycle A E F G hE hF hG)

theorem rawTarget_holds : rawTarget := by
  intro V _ _ A E hE
  exact ⟨canonicalNormalQuotientEquiv A E hE, rfl,
    canonicalNormalQuotientEquiv_mk A E hE,
    canonicalNormalQuotientEquiv_symm_apply A E hE,
    quotientProjection_continuous A, quotientProjection_isOpenMap A⟩

theorem transitionTarget_holds : transitionTarget := by
  intro V _ _ A E F hE hF
  exact ⟨canonicalNormalQuotientEquiv A E hE, canonicalNormalQuotientEquiv A F hF,
    rfl, rfl, canonicalNormalQuotientEquiv_transition A E F hE hF⟩

end Poincare4D.ActualNormalQuotientCoordinates
