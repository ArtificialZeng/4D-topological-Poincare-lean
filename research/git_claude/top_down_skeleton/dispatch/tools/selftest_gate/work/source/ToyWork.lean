import ToyBase
/-! Self-test of the lead's gate generator (round 18): the "worker" side. -/
theorem toy_h1_holds : ToyH1 := toy_h1
theorem toy_closed (k : Nat) (h2 : ToyH2) (_hk : k = k) : ToyGoal := toy_master k toy_h1_holds h2 _hk
theorem toy_t1 : ∃ n : Nat, ToyC n ∧ ToyC n ∧ ToyZ n := ⟨0, rfl, rfl, Nat.zero_add 0⟩
theorem toy_wrong (k : Nat) (h1 : ToyH1) (_hk : k = k) : ToyGoal := fun n => (h1 n).trans (Nat.zero_add n).symm
theorem toy_dep_closed (k : Nat) (h2 : ToyH2) : ToyGoal := toy_dep k 0 rfl h2
theorem toy_dep_wrong (k : Nat) (j : Fin (k + 1)) (h2 : ToyH2) : ToyGoal := toy_dep k j rfl h2
