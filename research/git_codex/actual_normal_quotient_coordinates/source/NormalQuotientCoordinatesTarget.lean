import NormalTransition
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualNormalQuotientCoordinates
open ActualNormalTransition

/-- Frozen raw target in the canonical quotient topology. No continuity
of a desired coordinate map is supplied as a hypothesis. -/
def rawTarget : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : ℂ →L[ℝ] V) (E : (ℂ × ℂ) ≃L[ℝ] V) (hE : ∀ u, E (u, 0) = A u),
    ∃ Q : (V ⧸ A.range) ≃L[ℝ] ℂ,
      Q.toLinearEquiv = trueNormalQuotientEquiv A E hE ∧
      (∀ v : V, Q (Submodule.Quotient.mk v) = (E.symm v).2) ∧
      (∀ w : ℂ, Q.symm w = Submodule.Quotient.mk (E (0, w))) ∧
      Continuous (fun v : V => (Submodule.Quotient.mk v : V ⧸ A.range)) ∧
      IsOpenMap (fun v : V => (Submodule.Quotient.mk v : V ⧸ A.range))

/-- Exact transition on the same canonically topologized normal quotient. -/
def transitionTarget : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : ℂ →L[ℝ] V) (E F : (ℂ × ℂ) ≃L[ℝ] V)
    (hE : ∀ u, E (u, 0) = A u) (hF : ∀ u, F (u, 0) = A u),
    ∃ QE QF : (V ⧸ A.range) ≃L[ℝ] ℂ,
      QE.toLinearEquiv = trueNormalQuotientEquiv A E hE ∧
      QF.toLinearEquiv = trueNormalQuotientEquiv A F hF ∧
      QE.symm.trans QF = normalChangeEquiv A E F hE hF

end Poincare4D.ActualNormalQuotientCoordinates
