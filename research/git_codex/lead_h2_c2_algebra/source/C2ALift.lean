import C2ARow

namespace Poincare4D.H2.C2Algebra
open Matrix

def ColOp.lift {m : ℕ} : ColOp m → ColOp (m + 1)
  | .slide i j h c => .slide i.castSucc j.castSucc (by simpa using h) c
  | .negate i => .negate i.castSucc
  | .swap i j => .swap i.castSucc j.castSucc

def dropLast {n m : ℕ} (A : Matrix (Fin n) (Fin (m + 1)) ℤ) :
    Matrix (Fin n) (Fin m) ℤ := fun a b => A a b.castSucc

theorem dropLast_mul_lift_op {n m : ℕ} (A : Matrix (Fin n) (Fin (m + 1)) ℤ)
    (op : ColOp m) : dropLast (A * op.lift.toMatrix) = dropLast A * op.toMatrix := by
  ext a b
  cases op with
  | slide i j h c => simp only [dropLast, ColOp.lift, mul_slide, Fin.castSucc_inj]
  | negate i => simp only [dropLast, ColOp.lift, mul_negate, Fin.castSucc_inj]
  | swap i j =>
    simp only [dropLast, ColOp.lift, mul_swap]
    by_cases hi : b = i
    · subst b; simp
    · by_cases hj : b = j
      · subst b; simp
      · simp [Equiv.swap_apply_of_ne_of_ne hi hj, Equiv.swap_apply_of_ne_of_ne
          (show b.castSucc ≠ i.castSucc by simpa) (show b.castSucc ≠ j.castSucc by simpa)]

theorem mul_lift_op_last {n m : ℕ} (A : Matrix (Fin n) (Fin (m + 1)) ℤ)
    (op : ColOp m) (a : Fin n) : (A * op.lift.toMatrix) a (Fin.last m) = A a (Fin.last m) := by
  cases op with
  | slide i j h c =>
    simp only [ColOp.lift, mul_slide]
    simp [(Fin.castSucc_lt_last j).ne']
  | negate i =>
    simp only [ColOp.lift, mul_negate]
    simp [(Fin.castSucc_lt_last i).ne']
  | swap i j =>
    simp only [ColOp.lift, mul_swap]
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last i).ne'
      (Fin.castSucc_lt_last j).ne']

theorem dropLast_mul_lift {n m : ℕ} (A : Matrix (Fin n) (Fin (m + 1)) ℤ)
    (L : List (ColOp m)) :
    dropLast (A * colOpsMatrix (L.map ColOp.lift)) = dropLast A * colOpsMatrix L := by
  induction L generalizing A with
  | nil => simp
  | cons op L ih =>
    simp only [List.map_cons, colOpsMatrix_cons]
    rw [← Matrix.mul_assoc, ih, dropLast_mul_lift_op, Matrix.mul_assoc]

theorem mul_lift_last {n m : ℕ} (A : Matrix (Fin n) (Fin (m + 1)) ℤ)
    (L : List (ColOp m)) (a : Fin n) :
    (A * colOpsMatrix (L.map ColOp.lift)) a (Fin.last m) = A a (Fin.last m) := by
  induction L generalizing A with
  | nil => simp
  | cons op L ih =>
    simp only [List.map_cons, colOpsMatrix_cons]
    rw [← Matrix.mul_assoc, ih, mul_lift_op_last]

end Poincare4D.H2.C2Algebra
