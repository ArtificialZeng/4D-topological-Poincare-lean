import Submission.P4D.Port436
import Submission.P4D.FiniteAnnularIteration

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The exact finite-prefix ledger used for the original countable annular
construction. The recurrence adds a complete layer without renumbering it. -/
noncomputable section
set_option autoImplicit false
open Set
namespace LashofActualStageHoleGlobalization

theorem ledger_eq_prefix {X : Type*} (R T : ℕ → Set X)
    (hzero : R 0 = ∅) (hstep : ∀ n, R (n+1) = R n ∪ T n) (n : ℕ) :
    R n = ⋃ m : Fin n, T m.val := by
  induction n with
  | zero => simpa using hzero
  | succ n ih =>
    rw [hstep, ih]
    ext x
    constructor
    · intro hx
      rcases hx with hx | hx
      · obtain ⟨m, hm⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨⟨m.val, Nat.lt_succ_of_lt m.isLt⟩, hm⟩
      · exact mem_iUnion.mpr ⟨⟨n, Nat.lt_succ_self n⟩, hx⟩
    · intro hx
      obtain ⟨m, hm⟩ := mem_iUnion.mp hx
      by_cases h : m.val < n
      · exact Or.inl (mem_iUnion.mpr ⟨⟨m.val,h⟩,hm⟩)
      · have heq : m.val = n := by omega
        exact Or.inr (heq ▸ hm)

theorem layer_subset_ledger {X : Type*} (R T : ℕ → Set X)
    (hzero : R 0 = ∅) (hstep : ∀ n, R (n+1) = R n ∪ T n)
    {m n : ℕ} (hmn : m < n) : T m ⊆ R n := by
  rw [ledger_eq_prefix R T hzero hstep n]
  exact subset_iUnion_of_subset (⟨m,hmn⟩ : Fin n) (Subset.rfl)

end LashofActualStageHoleGlobalization
