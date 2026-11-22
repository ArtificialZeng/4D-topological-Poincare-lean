import H3XUnitPasses
import Mathlib.Data.Matrix.Basis

/-! Signed hit bookkeeping for one elementary descending-handle slide.
The split is indexed by actual hit types when used by the geometric port. -/
set_option autoImplicit false
open scoped BigOperators
namespace Poincare4D.H3X

open Matrix

variable {D A : Type*}

structure SignedHitTable (D A : Type*) where
  hit : D → A → Type
  finite : ∀ k α, Fintype (hit k α)
  sign : ∀ k α, hit k α → ℤ
  sign_unit : ∀ k α p, sign k α p = 1 ∨ sign k α p = -1

def SignedHitTable.entry (S : SignedHitTable D A) (k : D) (α : A) : ℤ :=
  letI := S.finite k α
  ∑ p : S.hit k α, S.sign k α p

def SignedHitTable.eval [Fintype D] (S : SignedHitTable D A) (v : D → ℤ) (α : A) : ℤ :=
  ∑ k, v k * S.entry k α

variable [DecidableEq D] [Fintype D]

structure SignedSlideSplit (old new : SignedHitTable D A) (e : TransvectionStruct D ℤ) where
  other : ∀ k, k ≠ e.j → ∀ α, new.hit k α ≃ old.hit k α
  other_sign : ∀ k (hk : k ≠ e.j) α p, new.sign k α p = old.sign k α (other k hk α p)
  moved : ∀ α, new.hit e.j α ≃ old.hit e.j α ⊕ old.hit e.i α
  moved_sign : ∀ α p, new.sign e.j α p =
    Sum.elim (old.sign e.j α) (fun q => e.c * old.sign e.i α q) (moved α p)

theorem SignedSlideSplit.entry_other {S S' : SignedHitTable D A} {e : TransvectionStruct D ℤ}
    (s : SignedSlideSplit S S' e) (k : D) (hk : k ≠ e.j) (α : A) :
    S'.entry k α = S.entry k α := by
  letI := S.finite k α
  letI := S'.finite k α
  exact Fintype.sum_equiv (s.other k hk α) _ _ (s.other_sign k hk α)

theorem SignedSlideSplit.entry_moved {S S' : SignedHitTable D A} {e : TransvectionStruct D ℤ}
    (s : SignedSlideSplit S S' e) (α : A) :
    S'.entry e.j α = S.entry e.j α + e.c * S.entry e.i α := by
  letI := S.finite e.j α
  letI := S.finite e.i α
  letI := S'.finite e.j α
  unfold SignedHitTable.entry
  rw [Fintype.sum_equiv (s.moved α) _ _ (s.moved_sign α)]
  rw [Fintype.sum_sum_type, Finset.mul_sum]
  rfl

theorem transvection_mulVec_eq (e : TransvectionStruct D ℤ) (v : D → ℤ) :
    e.toMatrix.mulVec v = v + (e.c * v e.j) • Pi.single e.i (1 : ℤ) := by
  rw [TransvectionStruct.toMatrix, transvection, add_mulVec, one_mulVec, single_mulVec_eq]

theorem signed_hits_follow_transvection {S S' : SignedHitTable D A} {e : TransvectionStruct D ℤ}
    (s : SignedSlideSplit S S' e) (v : D → ℤ) (α : A) :
    S'.eval v α = S.eval (e.toMatrix.mulVec v) α := by
  classical
  have h (k : D) : S'.entry k α = S.entry k α + (if k = e.j then e.c * S.entry e.i α else 0) := by
    by_cases hk : k = e.j
    · subst k
      simpa using s.entry_moved α
    · simp [hk, s.entry_other k hk α]
  unfold SignedHitTable.eval
  simp_rw [h, mul_add]
  rw [Finset.sum_add_distrib, transvection_mulVec_eq]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, add_mul]
  rw [Finset.sum_add_distrib]
  simp_rw [mul_ite, mul_zero, mul_one, ite_mul, zero_mul]
  simp [mul_left_comm, mul_assoc]

theorem transvection_not_identity_on_column (e : TransvectionStruct D ℤ) (hc : e.c ≠ 0) :
    e.toMatrix.mulVec (Pi.single e.j 1) ≠ Pi.single e.j 1 := by
  intro h
  have hi := congrFun h e.i
  rw [transvection_mulVec_eq] at hi
  simp [e.hij] at hi
  exact hc hi

/-- C2 composes the incidence rule along an actual indexed path of tables. -/
inductive SignedSlideTrace (initial : SignedHitTable D A) :
    Matrix D D ℤ → SignedHitTable D A → Type _ where
  | nil : SignedSlideTrace initial 1 initial
  | step {M : Matrix D D ℤ} {old new : SignedHitTable D A}
      (previous : SignedSlideTrace initial M old) (e : TransvectionStruct D ℤ)
      (h : e.c = 1 ∨ e.c = -1) (split : SignedSlideSplit old new e) :
      SignedSlideTrace initial (M * e.toMatrix) new

theorem signed_trace_incidence {S S' : SignedHitTable D A} {M : Matrix D D ℤ}
    (trace : SignedSlideTrace S M S') (v : D → ℤ) (α : A) :
    S'.eval v α = S.eval (M.mulVec v) α := by
  induction trace generalizing v with
  | nil => rw [one_mulVec]
  | step _ e _ split ih =>
    rw [signed_hits_follow_transvection split, ih, Matrix.mulVec_mulVec]

#print axioms signed_hits_follow_transvection
#print axioms transvection_not_identity_on_column
#print axioms signed_trace_incidence
end Poincare4D.H3X
