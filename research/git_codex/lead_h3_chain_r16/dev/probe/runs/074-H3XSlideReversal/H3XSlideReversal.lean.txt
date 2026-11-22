import H3XSlideIncidence

/-! Signed incidence under a one-handle orientation reversal. -/
set_option autoImplicit false
open scoped BigOperators
namespace Poincare4D.H3X

open Matrix
variable {D A : Type*} [DecidableEq D] [Fintype D]

structure SignedReversal (old new : SignedHitTable D A) (d : D) where
  matched : ∀ k α, new.hit k α ≃ old.hit k α
  sign : ∀ k α p, new.sign k α p =
    (if k = d then -1 else 1) * old.sign k α (matched k α p)

theorem SignedReversal.entry {O N : SignedHitTable D A} {d : D}
    (s : SignedReversal O N d) (k : D) (α : A) :
    N.entry k α = (if k = d then -1 else 1) * O.entry k α := by
  letI := O.finite k α
  letI := N.finite k α
  unfold SignedHitTable.entry
  rw [Fintype.sum_equiv (s.matched k α) (N.sign k α)
    (fun p => (if k = d then -1 else 1) * O.sign k α p) (s.sign k α)]
  rw [Finset.mul_sum]

theorem signed_hits_follow_reversal {O N : SignedHitTable D A} {d : D}
    (s : SignedReversal O N d) (v : D → ℤ) (α : A) :
    N.eval v α = O.eval ((orientationReversal d).mulVec v) α := by
  unfold SignedHitTable.eval
  apply Finset.sum_congr rfl
  intro k _
  rw [s.entry k α]
  simp only [orientationReversal, mulVec_diagonal]
  ring

#print axioms signed_hits_follow_reversal
end Poincare4D.H3X
