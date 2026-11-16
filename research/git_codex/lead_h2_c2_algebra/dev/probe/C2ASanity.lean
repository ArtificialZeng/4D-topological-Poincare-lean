import C2AStatements
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace Poincare4D.H2.C2Algebra

theorem sanity_slide_toMatrix {m : ℕ} (i j : Fin m) (h : i ≠ j) (c : ℤ) :
    ColOp.toMatrix (.slide i j h c) = Matrix.transvection i j c := rfl

theorem slide_column {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (i j : Fin m) (h : i ≠ j) (c : ℤ) (a : Fin n) :
    (A * ColOp.toMatrix (.slide i j h c)) a j = A a j + c * A a i := by
  exact Matrix.mul_transvection_apply_same i j a c A

def sanityOps : List (ColOp 2) :=
  [.slide 0 1 (by decide) (-1), .slide 1 0 (by decide) (-2)]

example : (!![2, 3] : Matrix (Fin 1) (Fin 2) ℤ) * colOpsMatrix sanityOps = !![0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sanityOps, colOpsMatrix, ColOp.toMatrix, Matrix.transvection,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.single, Matrix.one_apply]

example : (!![2, 3; 4, 6] : Matrix (Fin 2) (Fin 2) ℤ) * colOpsMatrix sanityOps =
    !![0, 1; 0, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sanityOps, colOpsMatrix, ColOp.toMatrix, Matrix.transvection,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.single, Matrix.one_apply]
end Poincare4D.H2.C2Algebra
