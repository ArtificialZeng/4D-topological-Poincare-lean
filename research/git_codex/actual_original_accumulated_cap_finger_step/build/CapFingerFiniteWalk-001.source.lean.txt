-- Adapted with attribution from the independent reviewer ReviewInduction.lean (phase-1 review).
import Mathlib.Data.Set.Card
import Lean.Elab.Tactic.Omega

noncomputable section
open Set
namespace Poincare4D.ActualOriginalAccumulatedCapFingerStep.FiniteIteration

-- Generic finite induction only. No geometric producer is supplied.
theorem terminal_removed {σ α : Type} (V : σ → Prop) (M Rmv : σ → Set α)
    (M₀ : Set α)
    (ledger : ∀ s, V s → Rmv s ⊆ M₀ ∧ M s = M₀ \ Rmv s)
    (s : σ) (hs : V s) (he : M s = ∅) : Rmv s = M₀ := by
  obtain ⟨hsub,hl⟩ := ledger s hs
  apply Set.Subset.antisymm hsub
  intro a ha
  by_contra hn
  have : a ∈ M s := hl.symm ▸ ⟨ha,hn⟩
  simp [he] at this

theorem finite_walk {σ α : Type} (V : σ → Prop) (M Rmv : σ → Set α)
    (M₀ : Set α) (Edge : σ → σ → α → Prop)
    (fin : ∀ s, V s → (M s).Finite)
    (ledger : ∀ s, V s → Rmv s ⊆ M₀ ∧ M s = M₀ \ Rmv s)
    (step : ∀ s, V s → ∀ a ∈ M s, ∃ s', V s' ∧ Edge s s' a ∧
      (M s').ncard + 1 = (M s).ncard) :
    ∀ (n : ℕ) (s : σ), V s → (M s).ncard = n →
    ∃ states : ℕ → σ, states 0 = s ∧ (∀ k ≤ n, V (states k)) ∧
      (∀ k < n, ∃ a ∈ M (states k), Edge (states k) (states (k+1)) a ∧
        (M (states (k+1))).ncard + 1 = (M (states k)).ncard) ∧
      M (states n) = ∅ ∧ Rmv (states n) = M₀ := by
  classical
  intro n
  induction n with
  | zero =>
    intro s hs hn
    have he : M s = ∅ := (Set.ncard_eq_zero (fin s hs)).mp hn
    exact ⟨fun _ => s, rfl, fun _ _ => hs, by omega, he,
      terminal_removed V M Rmv M₀ ledger s hs he⟩
  | succ n ih =>
    intro s hs hn
    have hp : 0 < (M s).ncard := by omega
    obtain ⟨a,ha⟩ := (Set.ncard_pos (fin s hs)).mp hp
    obtain ⟨s',hs',hedge,hcount⟩ := step s hs a ha
    have hn' : (M s').ncard = n := by omega
    obtain ⟨tail,hzero,hvalid,hedges,hempty,hremoved⟩ := ih s' hs' hn'
    refine ⟨(fun k => match k with | 0 => s | k+1 => tail k), rfl, ?_, ?_, hempty, hremoved⟩
    · intro k hk
      cases k with
      | zero => exact hs
      | succ k => exact hvalid k (by omega)
    · intro k hk
      cases k with
      | zero => exact ⟨a,ha, by simpa only [Nat.zero_add,hzero] using hedge,
          by simpa only [Nat.zero_add,hzero] using hcount⟩
      | succ k => exact hedges k (by omega)


#print axioms finite_walk
end Poincare4D.ActualOriginalAccumulatedCapFingerStep.FiniteIteration
