import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open Set

namespace DSTubeModel

abbrev E3 := ℝ × ℝ × ℝ
abbrev Model := ℝ × E3

/-- The axial chart `s ↦ log (s + 2)` on `(-2, ∞)`. -/
def axial (s : ℝ) : ℝ := Real.log (s + 2)

/-- The core-only transverse norm. -/
def norm3 (v : E3) : ℝ := |v.1| + |v.2.1| + |v.2.2|

/-- The trumpet region: axial coordinate above -2, transverse radius below `2 r s`. -/
def Umodel (r : ℝ → ℝ) : Set Model := {p | -2 < p.1 ∧ norm3 p.2 < 2 * r p.1}

/-- Componentwise scaling of `E3` by a real scalar. -/
def smul3 (a : ℝ) (v : E3) : E3 := (a * v.1, a * v.2.1, a * v.2.2)

/-- The radial ball-to-space map `w ↦ w / (1 - norm3 w)`. -/
def radial3 (w : E3) : E3 := smul3 (1 / (1 - norm3 w)) w

/-- The radial inverse `u ↦ u / (1 + norm3 u)`. -/
def radial3Inv (u : E3) : E3 := smul3 (1 / (1 + norm3 u)) u

theorem norm3_nonneg (v : E3) : 0 ≤ norm3 v := by
  unfold norm3
  positivity

theorem norm3_smul3 (a : ℝ) (ha : 0 ≤ a) (v : E3) : norm3 (smul3 a v) = a * norm3 v := by
  unfold norm3 smul3
  simp only [abs_mul, abs_of_nonneg ha]
  ring

theorem norm3_inv_lt_one (u : E3) : norm3 (radial3Inv u) < 1 := by
  have h0 := norm3_nonneg u
  have h1 : 0 < 1 + norm3 u := by linarith
  calc norm3 (radial3Inv u) = (1 / (1 + norm3 u)) * norm3 u :=
        norm3_smul3 (1 / (1 + norm3 u)) (by positivity) u
    _ = norm3 u / (1 + norm3 u) := by ring
    _ < 1 := by
        rw [div_lt_one h1]
        linarith

end DSTubeModel
