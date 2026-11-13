import R34Row3
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

namespace Poincare4D.Thm51Rows34

abbrev CylSVec := EuclideanSpace ℝ (Fin 3)

/-- The radial gauge of the cylinder centred at height one half. -/
def CylSN (u : CylSVec) : ℝ :=
  max (Real.sqrt (u 0 ^ 2 + u 1 ^ 2)) (2 * |u 2|)

def CylSComplex (u : CylSVec) : ℂ := ⟨u 0, u 1⟩

lemma CylSN_eq (u : CylSVec) :
    CylSN u = max ‖CylSComplex u‖ (2 * |u 2|) := by
  simp [CylSN, CylSComplex, Complex.norm_def, Complex.normSq_apply, pow_two]

lemma CylSN_nonneg (u : CylSVec) : 0 ≤ CylSN u :=
  le_trans (Real.sqrt_nonneg _) (le_max_left _ _)

lemma CylSN_smul (r : ℝ) (hr : 0 ≤ r) (u : CylSVec) :
    CylSN (r • u) = r * CylSN u := by
  have hc : CylSComplex (r • u) = r • CylSComplex u := by
    apply Complex.ext <;> simp [CylSComplex]
  rw [CylSN_eq, hc, norm_smul_of_nonneg hr, CylSN_eq,
    mul_max_of_nonneg _ _ hr]
  congr 1
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr]
  ring

lemma CylSN_eq_zero_iff (u : CylSVec) : CylSN u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have h₁ : ‖CylSComplex u‖ ≤ 0 := by rw [← h, CylSN_eq]; exact le_max_left _ _
    have h₂ : 2 * |u 2| ≤ 0 := by rw [← h, CylSN_eq]; exact le_max_right _ _
    have hc : CylSComplex u = 0 := norm_eq_zero.mp (le_antisymm h₁ (norm_nonneg _))
    have hz : u 2 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (u 2)])
    apply PiLp.ext
    intro i
    fin_cases i
    · exact congrArg Complex.re hc
    · exact congrArg Complex.im hc
    · exact hz
  · rintro rfl
    simp [CylSN]

lemma CylSN_pos {u : CylSVec} (h : u ≠ 0) : 0 < CylSN u :=
  lt_of_le_of_ne (CylSN_nonneg u) (Ne.symm (mt (CylSN_eq_zero_iff u).mp h))

lemma CylS_continuous_N : Continuous CylSN := by
  have h (i : Fin 3) : Continuous (fun u : CylSVec => u i) :=
    (EuclideanSpace.proj i).continuous
  exact (((h 0).pow 2 |>.add ((h 1).pow 2)).sqrt).max
    (continuous_const.mul (h 2).abs)

end Poincare4D.Thm51Rows34
