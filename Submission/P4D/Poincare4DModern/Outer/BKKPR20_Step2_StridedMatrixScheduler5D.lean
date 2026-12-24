import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_BlockMatrixActions5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A finite scheduler for the locally finite strided block rounds of Step 2.

The geometric operation at one color is supplied by the parallel-pasting
theorem for that color. This scheduler keeps all future blocks unchanged until
their turn and keeps completed intersection entries from later updates. No
infinitely many successive modifications of one point are required.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open scoped BigOperators

section

variable {State α κ X : Type*} {rank : ℕ → ℕ}
variable (e : (Σ k : ℕ, Fin (rank k)) ≃ κ)
variable (att : State → κ → X) (entry : State → α → κ → ℤ)
variable (Q : ∀ k : ℕ, Matrix (Fin (rank k)) (Fin (rank k)) ℤ)

/-- Target matrix entry after processing one block.
The row is indexed by a fixed sphere of the opposite family. -/
def step2BlockTargetEntry (A : State) (a : α) (k : ℕ) (r : Fin (rank k)) : ℤ :=
  ∑ q : Fin (rank k), entry A a (e ⟨k, q⟩) * Q k q r

/-- At stage c, all strictly earlier residues have the required final
matrix, and all other blocks still have their initial attaching spheres
and initial entries. -/
def Step2StridedInvariant (N c : ℕ) (A B : State) : Prop :=
  (∀ k (r : Fin (rank k)), c ≤ k % N → att B (e ⟨k, r⟩) = att A (e ⟨k, r⟩)) ∧
  (∀ k (r : Fin (rank k)) (a : α), c ≤ k % N →
    entry B a (e ⟨k, r⟩) = entry A a (e ⟨k, r⟩)) ∧
  (∀ k (r : Fin (rank k)) (a : α), k % N < c →
    entry B a (e ⟨k, r⟩) = step2BlockTargetEntry e entry Q A a k r)

/-- A single color update preserves the strided induction invariant. -/
theorem step2StridedInvariant_succ
    {N c : ℕ} {A S B : State}
    (hInv : Step2StridedInvariant e att entry Q N c A S)
    (hAtt_pres : ∀ k (r : Fin (rank k)), k % N ≠ c →
      att B (e ⟨k, r⟩) = att S (e ⟨k, r⟩))
    (hEntry_pres : ∀ k (r : Fin (rank k)) (a : α), k % N ≠ c →
      entry B a (e ⟨k, r⟩) = entry S a (e ⟨k, r⟩))
    (hAct : ∀ k (r : Fin (rank k)) (a : α), k % N = c →
      entry B a (e ⟨k, r⟩) = step2BlockTargetEntry e entry Q S a k r) :
    Step2StridedInvariant e att entry Q N (c + 1) A B := by
  rcases hInv with ⟨hAtt, hEntry, hDone⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k r hk
    exact (hAtt_pres k r (by omega)).trans (hAtt k r (by omega))
  · intro k r a hk
    exact (hEntry_pres k r a (by omega)).trans (hEntry k r a (by omega))
  · intro k r a hk
    by_cases hkc : k % N = c
    · rw [hAct k r a hkc]
      unfold step2BlockTargetEntry
      exact Finset.sum_congr rfl fun q _ => by rw [hEntry k q a (by omega)]
    · exact (hEntry_pres k r a hkc).trans (hDone k r a (by omega))

/-- The induction invariant holds before any color is processed. -/
theorem step2StridedInvariant_zero (N : ℕ) (A : State) :
    Step2StridedInvariant e att entry Q N 0 A A := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, ?_⟩
  intro k r a hk
  exact (Nat.not_lt_zero _ hk).elim

/-- A scheduler variant returning the invariant at any valid stage. -/
theorem exists_step2_strided_stage
    (N : ℕ) (A : State) (Good : ℕ → State → Prop) (hA : Good 0 A)
    (hColor : ∀ c, c < N → ∀ S, Good c S →
      Step2StridedInvariant e att entry Q N c A S →
      ∃ B, Good (c + 1) B ∧
        (∀ k (r : Fin (rank k)), k % N ≠ c →
          att B (e ⟨k, r⟩) = att S (e ⟨k, r⟩)) ∧
        (∀ k (r : Fin (rank k)) (a : α), k % N ≠ c →
          entry B a (e ⟨k, r⟩) = entry S a (e ⟨k, r⟩)) ∧
        (∀ k (r : Fin (rank k)) (a : α), k % N = c →
          entry B a (e ⟨k, r⟩) = step2BlockTargetEntry e entry Q S a k r))
    (c : ℕ) (hc : c ≤ N) :
    ∃ S, Good c S ∧ Step2StridedInvariant e att entry Q N c A S := by
  induction c with
  | zero => exact ⟨A, hA, step2StridedInvariant_zero e att entry Q N A⟩
  | succ c ih =>
    obtain ⟨S, hS, hInv⟩ := ih (Nat.le_of_succ_le hc)
    obtain ⟨B, hB, hAtt, hEntry, hAct⟩ := hColor c (by omega) S hS hInv
    exact ⟨B, hB, step2StridedInvariant_succ e att entry Q hInv hAtt hEntry hAct⟩

/-- Finite strided scheduling: given a valid color operation for each
residue c < N, run exactly those colors in order and obtain the original
row acted on by the prescribed finite matrix of every block.

The predicate Good c is freely chosen by the geometric user; in
particular it can carry the explicit uniform slab bound after c colors,
the same underlying cobordism/collar, and all geometric regularity.
The operation may consult the full induction invariant, so the proof
also works when it needs the original unprocessed sphere data.
-/
theorem exists_step2_strided_schedule
    (N : ℕ) (hN : 0 < N) (A : State)
    (Good : ℕ → State → Prop) (hA : Good 0 A)
    (hColor : ∀ c, c < N → ∀ S, Good c S →
      Step2StridedInvariant e att entry Q N c A S →
      ∃ B, Good (c + 1) B ∧
        (∀ k (r : Fin (rank k)), k % N ≠ c →
          att B (e ⟨k, r⟩) = att S (e ⟨k, r⟩)) ∧
        (∀ k (r : Fin (rank k)) (a : α), k % N ≠ c →
          entry B a (e ⟨k, r⟩) = entry S a (e ⟨k, r⟩)) ∧
        (∀ k (r : Fin (rank k)) (a : α), k % N = c →
          entry B a (e ⟨k, r⟩) = step2BlockTargetEntry e entry Q S a k r)) :
    ∃ B, Good N B ∧ ∀ (a : α) (k : ℕ) (r : Fin (rank k)),
      entry B a (e ⟨k, r⟩) = step2BlockTargetEntry e entry Q A a k r := by
  obtain ⟨B, hB, hInv⟩ := exists_step2_strided_stage e att entry Q N A Good hA hColor N le_rfl
  exact ⟨B, hB, fun a k r => hInv.2.2 k r a (Nat.mod_lt k hN)⟩

end

#print axioms exists_step2_strided_schedule
#print axioms exists_step2_strided_stage

end Poincare4DModern.Outer
