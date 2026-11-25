/-! Self-test of the lead's gate generator (round 18): the "accepted" side. Toy statements on Lean core only. -/
def ToyH1 : Prop := ∀ n : Nat, n + 0 = n
def ToyH2 : Prop := ∀ n : Nat, 0 + n = n
def ToyGoal : Prop := ∀ n : Nat, n + 0 = 0 + n
theorem toy_h1 : ToyH1 := fun _ => rfl
theorem toy_master (k : Nat) (h1 : ToyH1) (h2 : ToyH2) (_hk : k = k) : ToyGoal :=
  fun n => (h1 n).trans (h2 n).symm
def ToyC (n : Nat) : Prop := n = n
def ToyX (n : Nat) : Prop := n + 0 = n
def ToyZ (n : Nat) : Prop := 0 + n = n
theorem toy_src : ∃ n : Nat, ToyC n ∧ ToyC n ∧ ToyC (n + 1) ∧ (ToyX n → ToyX n → ToyZ n) :=
  ⟨0, rfl, rfl, rfl, fun _ _ => Nat.zero_add 0⟩
theorem toy_dep (k : Nat) (j : Fin (k + 1)) (hj : j = j) (h2 : ToyH2) : ToyGoal :=
  fun n => (Nat.add_zero n).trans (h2 n).symm
