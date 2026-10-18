import Mathlib.Tactic
theorem axletest (n : ℕ) : n + 1 > n := by
  skip; omega

#print axioms axletest
