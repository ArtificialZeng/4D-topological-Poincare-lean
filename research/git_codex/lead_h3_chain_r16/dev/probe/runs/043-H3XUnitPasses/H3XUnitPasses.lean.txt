import H3XProbeModels

/-! The GL lattice factorization in individual signed unit slides and
individual reversals, with no simultaneous sign-change generator. -/
set_option autoImplicit false
namespace Poincare4D.H3X
open Matrix

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

def orientationReversal (k : ι) : Matrix ι ι ℤ :=
  diagonal fun j => if j = k then -1 else 1

inductive UnitPassProduct : Matrix ι ι ℤ → Prop
  | one : UnitPassProduct 1
  | plus (i j : ι) (hij : i ≠ j) : UnitPassProduct (transvection i j 1)
  | minus (i j : ι) (hij : i ≠ j) : UnitPassProduct (transvection i j (-1))
  | reverse (k : ι) : UnitPassProduct (orientationReversal k)
  | mul {A B : Matrix ι ι ℤ} : UnitPassProduct A → UnitPassProduct B → UnitPassProduct (A * B)

private theorem unit_pass_of_transvection (i j : ι) (hij : i ≠ j) (c : ℤ) :
    UnitPassProduct (transvection i j c) := by
  induction c using Int.induction_on with
  | zero =>
    rw [transvection_zero]
    exact UnitPassProduct.one
  | succ n ih =>
    simpa [transvection_mul_transvection_same i j hij] using
      UnitPassProduct.mul ih (UnitPassProduct.plus i j hij)
  | pred n ih =>
    simpa [transvection_mul_transvection_same i j hij, sub_eq_add_neg,
      Int.natCast_succ, neg_add_rev, add_comm] using
      UnitPassProduct.mul ih (UnitPassProduct.minus i j hij)

private theorem unit_pass_sign_set (s : Finset ι) :
    UnitPassProduct (diagonal fun j => if j ∈ s then -1 else 1) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (UnitPassProduct.one : UnitPassProduct (1 : Matrix ι ι ℤ))
  | @insert k s hk ih =>
    have hm := UnitPassProduct.mul (UnitPassProduct.reverse k) ih
    unfold orientationReversal at hm
    rw [diagonal_mul_diagonal] at hm
    convert hm using 1
    congr 1
    funext j
    by_cases hj : j = k
    · subst j
      simp [hk]
    · simp [hj]

theorem unit_pass_of_product {M : Matrix ι ι ℤ} (h : SlideProduct M) : UnitPassProduct M := by
  induction h with
  | one => exact UnitPassProduct.one
  | slide t => exact unit_pass_of_transvection t.i t.j t.hij t.c
  | signs d hd =>
    let s := Finset.univ.filter (fun i => d i = -1)
    have he : (fun j => if j ∈ s then (-1 : ℤ) else 1) = d := by
      funext j
      rcases Int.isUnit_iff.mp (hd j) with h | h <;> simp [s, h]
    rw [← he]
    exact unit_pass_sign_set s
  | mul a b ha hb => exact UnitPassProduct.mul ha hb

theorem gl_generated_by_unit_passes {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (h : IsUnit M.det) : UnitPassProduct M :=
  unit_pass_of_product (slide_generation M h)

theorem rankTwoMatrix_unit_passes : UnitPassProduct rankTwoMatrix :=
  unit_pass_of_product rankTwoMatrix_generated

#print axioms gl_generated_by_unit_passes
#print axioms rankTwoMatrix_unit_passes
end Poincare4D.H3X
