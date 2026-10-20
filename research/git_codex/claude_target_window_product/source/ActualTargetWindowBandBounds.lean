import ActualTargetWindowRealization
import ActualBoundaryPsiTubeSym

/-!
The actual piecewise floor-band level stays in the short unwrapped target window.
The hook bound uses the original cross-section radius and flattening constants.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.TargetWindowProduct

open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.BingShrinking.Whitehead

/-- Every point of the original closed floor band has its actual level in the
short unwrapped window, including both floor seams and both hook seams. -/
theorem bandLev_mem_windowInterval {p : ℝ × ℂ} (hp : p ∈ Bpar) :
    bandLev p ∈ windowInterval := by
  obtain ⟨hleft, hright, hnorm⟩ := hp
  change thF' ≤ bandLev p ∧ bandLev p ≤ 2 * Real.pi + 1 / 4
  unfold bandLev
  by_cases h1 : p.1 ≤ sW1
  · rw [ite_eq_left h1]
    refine ⟨ΘI_ge_of_sI hleft, ?_⟩
    unfold ΘI sW1 at *
    linarith
  · rw [ite_eq_right h1]
    by_cases h2 : p.1 ≤ sW2
    · rw [ite_eq_left h2]
      have hre : -2 ≤ p.2.re ∧ p.2.re ≤ 2 := by
        have h := abs_re_le_norm p.2
        rw [hnorm, abs_le] at h
        exact h
      have hc0 := cos_φA_nonneg (not_le.mp h1).le h2
      have hc1 := Real.cos_le_one (φA p.1)
      have hcoef : 0 ≤ 1 / 4 + wtr * p.2.re := by
        unfold wtr
        linarith [hre.1]
      have hprod0 : 0 ≤ (1 / 4 + wtr * p.2.re) * Real.cos (φA p.1) :=
        mul_nonneg hcoef hc0
      have hprod1 : (1 / 4 + wtr * p.2.re) * Real.cos (φA p.1) ≤
          1 / 4 + wtr * p.2.re := by
        exact (mul_le_mul_of_nonneg_left hc1 hcoef).trans_eq (mul_one _)
      unfold thF' θA wtε wtr at *
      constructor <;> nlinarith [hre.2]
    · rw [ite_eq_right h2]
      refine ⟨ΘIII_ge_of_sIII hright, ?_⟩
      have h2' : sW2 < p.1 := not_le.mp h2
      unfold ΘIII sW2 at *
      linarith

end Poincare4D.ActualBoundaryPsi.TargetWindowProduct
