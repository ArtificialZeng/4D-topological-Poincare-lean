import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.LinearIndependent.Defs

namespace Poincare4D.H2.C2Algebra

inductive ColOp (m : ℕ)
  | slide (i j : Fin m) (hij : i ≠ j) (c : ℤ)
  | negate (i : Fin m)
  | swap (i j : Fin m)

def ColOp.toMatrix {m : ℕ} : ColOp m → Matrix (Fin m) (Fin m) ℤ
  | .slide i j _ c => Matrix.transvection i j c
  | .negate i => Matrix.diagonal (fun k => if k = i then -1 else 1)
  | .swap i j => fun a b => if a = Equiv.swap i j b then 1 else 0

def colOpsMatrix {m : ℕ} (L : List (ColOp m)) : Matrix (Fin m) (Fin m) ℤ :=
  (L.map ColOp.toMatrix).prod

def columnReductionTarget : Prop :=
  ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin m) ℤ), ∃ (L : List (ColOp m)) (r : ℕ), r ≤ m ∧
    (∀ (i : Fin n) (j : Fin m), j.val < r → (A * colOpsMatrix L) i j = 0) ∧
    LinearIndependent ℤ (fun j : {j : Fin m // r ≤ j.val} =>
      fun i : Fin n => (A * colOpsMatrix L) i j.val)

def kernelBasisTarget : Prop :=
  ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin m) ℤ), ∃ (L : List (ColOp m)) (r : ℕ), r ≤ m ∧
    (∃ V : Matrix (Fin m) (Fin m) ℤ, colOpsMatrix L * V = 1 ∧ V * colOpsMatrix L = 1) ∧
    ∀ v : Fin m → ℤ, A.mulVec v = 0 ↔ ∃ w : Fin m → ℤ,
      (∀ j : Fin m, r ≤ j.val → w j = 0) ∧ v = (colOpsMatrix L).mulVec w

end Poincare4D.H2.C2Algebra
