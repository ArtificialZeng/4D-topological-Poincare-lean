import WhiteheadSpanningDisk
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
open Poincare4D.BingShrinking.Whitehead
#check @HasDerivAt.prodMk
#check @Real.hasDerivAt_cos
#check @Real.hasDerivAt_sin
example (R r c s : ℝ) : Matrix.det !![(0:ℝ), 0, R, 0; 0, 0, 0, R; c, -(r*s), 0, 0; s, r*c, 0, 0] = R^2 * r * (c^2 + s^2) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.succAbove]
