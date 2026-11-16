import B2SDiskCore
import Mathlib.Algebra.Polynomial.Roots
noncomputable section
set_option autoImplicit false
open Set Function
namespace Poincare4D.B2S
open Polynomial

def radialCenterCurve (t : ℝ) : ℂ := (t:ℂ) + (t:ℂ)*(t:ℂ)*Complex.I

def radialBadPolynomial (z w : ℂ) : Polynomial ℝ :=
  C (z.re^2+z.im^2-w.re^2-w.im^2) - C (2*(z.re-w.re))*X - C (2*(z.im-w.im))*X^2

theorem radialBadPolynomial_ne {z w : ℂ} (hne : z ≠ w) : radialBadPolynomial z w ≠ 0 := by
  intro h
  have h1 := congrArg (fun p : Polynomial ℝ => p.coeff 1) h
  have h2 := congrArg (fun p : Polynomial ℝ => p.coeff 2) h
  norm_num only [radialBadPolynomial,coeff_sub,coeff_C,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_zero] at h1 h2
  simp at h1 h2
  apply hne
  apply Complex.ext <;> linarith

theorem radialBadPolynomial_eval (z w : ℂ) (t : ℝ) :
    (radialBadPolynomial z w).eval t =
      Complex.normSq (z-radialCenterCurve t)-Complex.normSq (w-radialCenterCurve t) := by
  simp [radialBadPolynomial,radialCenterCurve,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

/-- A small shift of the center separates the radii of ANY given finite set of
unequal pairs. No general-position producer or worker target is assumed here. -/
theorem exists_small_separating_center (n : ℕ) (p q : Fin n → ℂ)
    (hne : ∀ i, p i ≠ q i) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℂ, ‖b‖ < ε ∧ ∀ i, ‖p i-b‖ ≠ ‖q i-b‖ := by
  let B : Set ℝ := ⋃ i : Fin n, {t | (radialBadPolynomial (p i) (q i)).IsRoot t}
  have hB : B.Finite := Set.finite_iUnion (fun i =>
    Polynomial.finite_setOfPred_isRoot (radialBadPolynomial_ne (hne i)))
  have hc : Continuous radialCenterCurve := by unfold radialCenterCurve; fun_prop
  let U : Set ℝ := {t | ‖radialCenterCurve t‖ < ε}
  have hU : IsOpen U := isOpen_lt (continuous_norm.comp hc) continuous_const
  have h0 : (0:ℝ) ∈ U := by simpa [U,radialCenterCurve] using hε
  obtain ⟨δ,hδ,hδU⟩ := Metric.isOpen_iff.mp hU 0 h0
  obtain ⟨t,ht,hnot⟩ : ∃ t ∈ Ioo 0 δ, t ∉ B := by
    by_contra hnone
    apply (Set.Ioo_infinite hδ)
    exact hB.subset (by intro t ht; by_contra hn; exact hnone ⟨t,ht,hn⟩)
  refine ⟨radialCenterCurve t,?_,?_⟩
  · apply hδU
    simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos ht.1] using ht.2
  · intro i heq
    have hnorm : Complex.normSq (p i-radialCenterCurve t) =
        Complex.normSq (q i-radialCenterCurve t) := by
      rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,heq]
    have hroot : (radialBadPolynomial (p i) (q i)).IsRoot t := by
      change (radialBadPolynomial (p i) (q i)).eval t = 0
      rw [radialBadPolynomial_eval,hnorm,sub_self]
    exact hnot (Set.mem_iUnion.mpr ⟨i,hroot⟩)
end Poincare4D.B2S
