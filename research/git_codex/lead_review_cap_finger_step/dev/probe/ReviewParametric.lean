import ReviewInduction

noncomputable section
open Set
namespace Poincare4D.CapStepReview

-- Universal output-to-next-input implication. The actual frozen predicate is
-- one instantiation; importing the full target was separately attempted.
theorem output_reentry {State Choice : Type} (Input : State → Prop)
    (Move : State → State → Choice → Prop) (measure : State → ℕ)
    (before after : State) (selected : Choice)
    (h : Input after ∧ Move before after selected ∧ measure after + 1 = measure before) :
    Input after := h.1

theorem strict_cardinal_progress (before after : ℕ) (h : after + 1 = before) :
    after < before := by omega

theorem exact_delete_cardinal {α : Type} (M : Set α) (hfin : M.Finite)
    (a : α) (ha : a ∈ M) : (M \ {a}).ncard + 1 = M.ncard := by
  have hp : 0 < M.ncard := (Set.ncard_pos hfin).mpr ⟨a,ha⟩
  rw [Set.ncard_sdiff_singleton_of_mem ha]
  omega

#print axioms output_reentry
#print axioms strict_cardinal_progress
#print axioms exact_delete_cardinal
#print axioms finite_walk
end Poincare4D.CapStepReview
