import C2AStatements

namespace Poincare4D.H2.C2Algebra
open Matrix

@[simp] theorem colOpsMatrix_nil {m : ℕ} : colOpsMatrix ([] : List (ColOp m)) = 1 := rfl
@[simp] theorem colOpsMatrix_cons {m : ℕ} (op : ColOp m) (L : List (ColOp m)) :
    colOpsMatrix (op :: L) = op.toMatrix * colOpsMatrix L := rfl
@[simp] theorem colOpsMatrix_append {m : ℕ} (L K : List (ColOp m)) :
    colOpsMatrix (L ++ K) = colOpsMatrix L * colOpsMatrix K := by
  simp [colOpsMatrix, List.map_append, List.prod_append]

@[simp] theorem slide_toMatrix {m : ℕ} (i j : Fin m) (h : i ≠ j) (c : ℤ) :
    ColOp.toMatrix (.slide i j h c) = transvection i j c := rfl

theorem mul_slide {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (i j : Fin m) (h : i ≠ j) (c : ℤ) (a : Fin n) (b : Fin m) :
    (A * ColOp.toMatrix (.slide i j h c)) a b =
      if b = j then A a j + c * A a i else A a b := by
  by_cases hb : b = j
  · subst b; simp
  · simp [hb, mul_transvection_apply_of_ne i j a b hb c A]

theorem mul_negate {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (i : Fin m) (a : Fin n) (b : Fin m) :
    (A * ColOp.toMatrix (.negate i)) a b = if b = i then -A a b else A a b := by
  simp only [ColOp.toMatrix, mul_diagonal]
  split <;> simp_all

theorem mul_swap {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (i j : Fin m) (a : Fin n) (b : Fin m) :
    (A * ColOp.toMatrix (.swap i j)) a b = A a (Equiv.swap i j b) := by
  rw [Matrix.mul_apply]
  simp [ColOp.toMatrix, mul_ite]

def ColOp.inv {m : ℕ} : ColOp m → ColOp m
  | .slide i j h c => .slide i j h (-c)
  | .negate i => .negate i
  | .swap i j => .swap i j

@[simp] theorem ColOp.inv_inv {m : ℕ} (op : ColOp m) : op.inv.inv = op := by
  cases op <;> simp [ColOp.inv]

theorem ColOp.mul_inv {m : ℕ} (op : ColOp m) : op.toMatrix * op.inv.toMatrix = 1 := by
  cases op with
  | slide i j h c => simp [inv, transvection_mul_transvection_same i j h]
  | negate i =>
      ext a b
      rw [inv, mul_negate]
      by_cases hb : b = i <;> by_cases ha : a = b <;>
        simp_all [ColOp.toMatrix, diagonal_apply, one_apply]
  | swap i j =>
      ext a b
      rw [inv, mul_swap]
      simp [ColOp.toMatrix, one_apply]

theorem ColOp.inv_mul {m : ℕ} (op : ColOp m) : op.inv.toMatrix * op.toMatrix = 1 := by
  simpa using op.inv.mul_inv

def inverseOps {m : ℕ} (L : List (ColOp m)) : List (ColOp m) := L.reverse.map ColOp.inv

@[simp] theorem colOpsMatrix_mul_inverse {m : ℕ} (L : List (ColOp m)) :
    colOpsMatrix L * colOpsMatrix (inverseOps L) = 1 := by
  induction L with
  | nil => simp [inverseOps]
  | cons op L ih =>
    simp only [inverseOps, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      colOpsMatrix_append, colOpsMatrix_cons, colOpsMatrix_nil, Matrix.mul_one]
    change (op.toMatrix * colOpsMatrix L) *
      (colOpsMatrix (inverseOps L) * op.inv.toMatrix) = 1
    rw [← Matrix.mul_assoc, Matrix.mul_assoc op.toMatrix, ih, Matrix.mul_one, op.mul_inv]

@[simp] theorem inverseOps_inverseOps {m : ℕ} (L : List (ColOp m)) :
    inverseOps (inverseOps L) = L := by
  simp [inverseOps, List.map_reverse, List.map_map, Function.comp_def]

@[simp] theorem colOpsMatrix_inverse_mul {m : ℕ} (L : List (ColOp m)) :
    colOpsMatrix (inverseOps L) * colOpsMatrix L = 1 := by
  simpa using colOpsMatrix_mul_inverse (inverseOps L)

theorem colOpsMatrix_invertible {m : ℕ} (L : List (ColOp m)) :
    ∃ V : Matrix (Fin m) (Fin m) ℤ, colOpsMatrix L * V = 1 ∧ V * colOpsMatrix L = 1 :=
  ⟨colOpsMatrix (inverseOps L), colOpsMatrix_mul_inverse L, colOpsMatrix_inverse_mul L⟩

end Poincare4D.H2.C2Algebra
