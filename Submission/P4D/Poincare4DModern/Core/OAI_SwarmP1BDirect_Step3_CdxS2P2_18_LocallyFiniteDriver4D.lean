import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_16_RichInactiveBase4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Function

/-- Countable local construction with a finite incidence list for each
object. Every step maintains unary and binary invariants, completes a room,
and changes only objects incident to that room. The resulting family
satisfies every completed-room condition simultaneously. No limit or
convergence of maps is needed: each object stabilizes after finitely many
steps. -/
theorem cdxS2P2_countable_room_driver
    {H A : Type} [Countable H] (X : A → Type) (Active : A → Finset H)
    (P : ∀ a, X a → Prop)
    (Q : ∀ a b, X a → X b → Prop)
    (Done : H → ∀ a, X a → Prop)
    (initial : ∀ a, X a)
    (hInit : ∀ a, P a (initial a))
    (hInitPw : ∀ a b, Q a b (initial a) (initial b))
    (hLocal : ∀ (h : H) (C : ∀ a, X a),
      (∀ a, P a (C a)) →
      (∀ a b, Q a b (C a) (C b)) →
      ∃ C' : ∀ a, X a,
        (∀ a, P a (C' a)) ∧
        (∀ a b, Q a b (C' a) (C' b)) ∧
        (∀ a, Done h a (C' a)) ∧
        (∀ j, j ≠ h → ∀ a, Done j a (C a) → Done j a (C' a)) ∧
        (∀ a, h ∉ Active a → C' a = C a)) :
    ∃ C : ∀ a, X a,
      (∀ a, P a (C a)) ∧ (∀ a b, Q a b (C a) (C b)) ∧
      (∀ h a, Done h a (C a)) := by
  classical
  obtain ⟨enum, hEnum⟩ := Countable.exists_injective_nat H
  let S (n : ℕ) := {C : ∀ a, X a //
    (∀ a, P a (C a)) ∧ (∀ a b, Q a b (C a) (C b)) ∧
    (∀ h, enum h < n → ∀ a, Done h a (C a))}
  let s0 : S 0 := ⟨initial, hInit, hInitPw, fun h hh => (Nat.not_lt_zero _ hh).elim⟩
  have hNext (n : ℕ) (s : S n) :
      ∃ s' : S (n + 1), ∀ a, (∀ h ∈ Active a, enum h ≠ n) → s'.1 a = s.1 a := by
    by_cases hn : ∃ h, enum h = n
    · obtain ⟨h,hEq⟩ := hn
      obtain ⟨C',hP,hQ,hD,hPres,hFix⟩ := hLocal h s.1 s.2.1 s.2.2.1
      refine ⟨⟨C',hP,hQ,?_⟩,fun a ha => hFix a (fun hm => ha h hm hEq)⟩
      intro j hj a
      by_cases he : j = h
      · subst j; exact hD a
      · refine hPres j he a (s.2.2.2 j ?_ a)
        have hne : enum j ≠ n := fun h => he (hEnum (h.trans hEq.symm))
        omega
    · refine ⟨⟨s.1,s.2.1,s.2.2.1,?_⟩,fun _ _ => rfl⟩
      intro h hh a
      have hne : enum h ≠ n := fun he => hn ⟨h,he⟩
      exact s.2.2.2 h (by omega) a
  let seq : ∀ n, S n := Nat.rec s0 (fun n s => Classical.choose (hNext n s))
  have hSeq (n : ℕ) (a : A) (ha : ∀ h ∈ Active a, enum h ≠ n) :
      (seq (n + 1)).1 a = (seq n).1 a :=
    Classical.choose_spec (hNext n (seq n)) a ha
  let N (a : A) := (Active a).sup enum + 1
  have hStep (a : A) (n : ℕ) (hn : N a ≤ n) : (seq (n + 1)).1 a = (seq n).1 a := by
    apply hSeq n a
    intro h hh heq
    have hle := Finset.le_sup (f := enum) hh
    change (Active a).sup enum + 1 ≤ n at hn
    omega
  have hStable (a : A) (n : ℕ) (hn : N a ≤ n) : (seq n).1 a = (seq (N a)).1 a := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hStep a n hn).trans ih
  let C (a : A) := (seq (N a)).1 a
  refine ⟨C,fun a => (seq (N a)).2.1 a,?_,?_⟩
  · intro a b
    let n := max (N a) (N b)
    have ha := hStable a n (le_max_left _ _)
    have hb := hStable b n (le_max_right _ _)
    change Q a b ((seq (N a)).1 a) ((seq (N b)).1 b)
    rw [← ha, ← hb]
    exact (seq n).2.2.1 a b
  · intro h a
    let n := max (N a) (enum h + 1)
    have ha := hStable a n (le_max_left _ _)
    change Done h a ((seq (N a)).1 a)
    rw [← ha]
    exact (seq n).2.2.2 h (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)) a

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_countable_room_driver
