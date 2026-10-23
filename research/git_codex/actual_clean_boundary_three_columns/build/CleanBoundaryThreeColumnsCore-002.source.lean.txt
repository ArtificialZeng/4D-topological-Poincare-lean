import CleanBoundaryThreeColumnsTarget
import Mathlib.Tactic.FinCases

noncomputable section
set_option autoImplicit false
open Set Function
universe u
namespace Poincare4D.ActualCleanBoundaryThreeColumns

/-- A relation among the three columns puts the last term in both planes.
The exact intersection line and B-injectivity kill its imaginary coefficient;
A-injectivity then kills the remaining real and imaginary coefficients. -/
theorem cleanBoundaryThreeColumnsTarget_holds : cleanBoundaryThreeColumnsTarget.{u} := by
  intro E _ _ A B hA hB hshared hinter
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hrel : c 0 • A 1 + c 1 • A Complex.I + c 2 • B Complex.I = 0 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hc
  have hAeq : A (c 0 • (1:ℂ) + c 1 • Complex.I) = -(c 2 • B Complex.I) := by
    rw [map_add, map_smul, map_smul]
    exact eq_neg_of_add_eq_zero_left hrel
  have hm : c 2 • B Complex.I ∈ A.range ⊓ B.range := by
    constructor
    · refine ⟨-(c 0 • (1:ℂ) + c 1 • Complex.I), ?_⟩
      change A (-(c 0 • (1:ℂ) + c 1 • Complex.I)) = c 2 • B Complex.I
      rw [map_neg, hAeq, neg_neg]
    · exact ⟨c 2 • Complex.I, B.map_smul (c 2) Complex.I⟩
  rw [hinter] at hm
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hm
  have hBeq : B (k • (1:ℂ)) = B (c 2 • Complex.I) := by
    simpa only [map_smul, ← hshared] using hk
  have hc2 : c 2 = 0 := by
    have hi := congrArg Complex.im (hB hBeq)
    simpa using hi.symm
  have hAz : A (c 0 • (1:ℂ) + c 1 • Complex.I) = A 0 := by
    rw [map_add, map_smul, map_smul, map_zero]
    simpa [hc2] using hrel
  have hz := hA hAz
  have hc0 : c 0 = 0 := by
    have hh := congrArg Complex.re hz
    simpa using hh
  have hc1 : c 1 = 0 := by
    have hh := congrArg Complex.im hz
    simpa using hh
  fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2

end Poincare4D.ActualCleanBoundaryThreeColumns
