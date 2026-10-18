import Mathlib.Tactic

/-! Arithmetic audit of the exact bounds consumed by the reference engulfing
proof. These are not geometric counterexamples and do not prove or disprove
four-dimensional Poincare or the corrected attachment contract. -/
namespace Poincare4D.M0Engulfing

/-- The estimate used in ExceptionalIntersection.lean:119--124. -/
def ExceptionalDimensionDrop (n p q : ℕ) : Prop :=
  ∀ a b d : ℕ, a ≤ q + 2 → b ≤ p + 1 → d + n + 2 ≤ a + b → d ≤ q - 2

theorem exceptionalDimensionDrop_high {n p q : ℕ}
    (hp : p + 3 ≤ n) (hq : 2 ≤ q) : ExceptionalDimensionDrop n p q := by
  intro a b d ha hb hd
  omega

/-- At (n,p,q)=(4,2,2), the available bound allows a one-dimensional
intersection. It does not supply the zero-dimensional exceptional set. -/
theorem exceptionalDimensionDrop_four_two_fails :
    ¬ ExceptionalDimensionDrop 4 2 2 := by
  intro h
  have := h 4 3 1 (by decide) (by decide) (by decide)
  omega

/-- At q=1, a zero-dimensional intersection is compatible with the numerical
estimate. The old low-dimensional proof excludes even that case. -/
theorem four_two_one_allows_point_intersection :
    ∃ a b d : ℕ, a ≤ 1 + 2 ∧ b ≤ 2 + 1 ∧ d + 4 + 2 ≤ a + b := by
  exact ⟨3, 3, 0, by decide, by decide, by decide⟩

/-- Connell's old choice r=p=n-3 must bound dual face card n-r by p+1. -/
theorem connell_old_balance_high {n : ℕ} (hn : 5 ≤ n) :
    n - (n - 3) ≤ (n - 3) + 1 := by omega

theorem connell_old_balance_four_fails :
    ¬ (4 - (4 - 3) ≤ (4 - 3) + 1) := by decide

/-- Choosing r=p=2 at n=4 fixes this outer arithmetic obstruction.
It supplies no engulfing theorem for that skeleton. -/
theorem connell_four_two_balance :
    2 + 1 ≤ 2 + 1 ∧ 4 - 2 ≤ 2 + 1 := by decide

end Poincare4D.M0Engulfing
