/-
DS114: controlled filled-hull exhaustion.

The variance helper for the five StepControl clauses and the compact
exhaustion obtained by filling the original exhaustion at a strictly
increasing cofinal sequence of indices.  No compactness of a desired hull and
no control of the new exhaustion are assumed.
-/
import FilledHullCompact
import ControlledExhaustion
import Mathlib.Topology.Compactness.SigmaCompact

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.ControlledFilledExhaustion
open FilledCompactHull ProperEndExhaustion
universe u v w

variable {W : Type u} {P : Type v} {Q : Type w}
  [TopologicalSpace W] [TopologicalSpace P] [TopologicalSpace Q]

/-- Weaken the protected compactum and enlarge the excluded starting
compactum: all five control clauses are antitone in the first compactum and
monotone in the second one. -/
theorem stepControl_mono
    (i : C(P,W)) (j : C(Q,W)) (H J : C(unitInterval × W,W))
    {K₀ K₁ L₀ L₁ : Set W}
    (h : StepControl i j H J K₁ L₀)
    (hK : K₀ ⊆ K₁) (hL : L₀ ⊆ L₁) :
    StepControl i j H J K₀ L₁ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t x hx hmem
    exact h.1 t x (fun h => hx (hL h)) (hK hmem)
  · intro t x hx hmem
    exact h.2.1 t x (fun h => hx (hL h)) (hK hmem)
  · intro x γ hγ
    obtain ⟨F, hF⟩ := h.2.2.1 x γ (fun t hmem => hγ t (hL hmem))
    exact ⟨F, fun t hmem => hF t (hK hmem)⟩
  · intro x γ hγ
    obtain ⟨F, hF⟩ := h.2.2.2.1 x γ (fun t hmem => hγ t (hL hmem))
    exact ⟨F, fun t hmem => hF t (hK hmem)⟩
  · intro x γ hγ
    obtain ⟨F, hF⟩ := h.2.2.2.2 x γ (fun t hmem => hγ t (hL hmem))
    exact ⟨F, fun t hmem => hF t (hK hmem)⟩

/-- The compact exhaustion obtained by filling the original exhaustion at a
strictly increasing, cofinal sequence of indices, with all five original
control clauses retained and with exact surviving components. -/
theorem exists_controlled_filled_exhaustion
    [T2Space W] [LocallyConnectedSpace W] [ConnectedSpace W]
    [WeaklyLocallyCompactSpace W]
    (i : C(P,W)) (j : C(Q,W)) (H J : C(unitInterval × W,W))
    (E : CompactExhaustion W)
    (hcontrol : ∀ n : ℕ, StepControl i j H J (E n) (E (n+1))) :
    ∃ (k : ℕ → ℕ) (E' : CompactExhaustion W),
      k 0 = 0 ∧
      StrictMono k ∧
      (∀ m : ℕ, ∃ n : ℕ, m < k n) ∧
      (∀ n : ℕ, E' n = filledHull (E (k n))) ∧
      (∀ n : ℕ, E n ⊆ E' n) ∧
      (∀ n : ℕ, StepControl i j H J (E' n) (E' (n+1))) ∧
      ∀ (n : ℕ) (x : W), x ∈ (E' n)ᶜ →
        connectedComponentIn (E' n)ᶜ x =
          connectedComponentIn (E (k n))ᶜ x ∧
        ¬ IsCompact (closure (connectedComponentIn (E' n)ᶜ x)) := by
  classical
  -- m(t) absorbs the filled hull of the t-th original level.
  let m : ℕ → ℕ := fun t =>
    (E.exists_superset_of_isCompact
      (isCompact_filledHull (E.isCompact t))).choose
  have hm : ∀ t : ℕ, filledHull (E t) ⊆ E (m t) := fun t =>
    (E.exists_superset_of_isCompact
      (isCompact_filledHull (E.isCompact t))).choose_spec
  -- j(t) = max t m(t), and k is its strict-successor iteration from 0.
  let jj : ℕ → ℕ := fun t => max t (m t)
  let k : ℕ → ℕ := fun n => Nat.recOn n 0 (fun _ ih => jj ih + 1)
  have hk0 : k 0 = 0 := rfl
  have hksucc : ∀ n : ℕ, k (n + 1) = jj (k n) + 1 := fun n => rfl
  have hkmono : StrictMono k := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [hksucc n]
    exact Nat.lt_succ_of_le (le_max_left _ _)
  have hkle : ∀ n : ℕ, n ≤ k n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
        rw [hksucc n]
        exact Nat.succ_le_succ (le_trans ih (le_max_left _ _))
  have hkcofinal : ∀ m : ℕ, ∃ n : ℕ, m < k n := by
    intro m
    exact ⟨m + 1, lt_of_lt_of_le (Nat.lt_succ_self m) (hkle (m + 1))⟩
  let E' : CompactExhaustion W := {
    toFun := fun n => filledHull (E (k n))
    isCompact' := fun n => isCompact_filledHull (E.isCompact (k n))
    subset_interior_succ' := by
      intro n
      have h1 : filledHull (E (k n)) ⊆ E (m (k n)) := hm (k n)
      have h2 : E (m (k n)) ⊆ E (jj (k n)) := E.subset (le_max_right _ _)
      have h3 : E (jj (k n)) ⊆ interior (E (jj (k n) + 1)) :=
        E.subset_interior_succ (jj (k n))
      have h4 : E (jj (k n) + 1) ⊆ filledHull (E (k (n + 1))) := by
        rw [hksucc n]
        exact subset_filledHull (E (k (n + 1)))
      exact h1.trans (h2.trans (h3.trans (interior_mono h4)))
    iUnion_eq' := by
      apply eq_univ_iff_forall.mpr
      intro x
      obtain ⟨n, hn⟩ := E.exists_mem x
      exact mem_iUnion.mpr
        ⟨n, subset_filledHull (E (k n)) (E.subset (hkle n) hn)⟩ }
  refine ⟨k, E', hk0, hkmono, hkcofinal, ?_, ?_, ?_, ?_⟩
  · intro n
    rfl
  · intro n
    exact (E.subset (hkle n)).trans (subset_filledHull (E (k n)))
  · intro n
    have hK : E' n ⊆ E (jj (k n)) := by
      change filledHull (E (k n)) ⊆ E (jj (k n))
      exact (hm (k n)).trans (E.subset (le_max_right _ _))
    have hL : E (jj (k n) + 1) ⊆ E' (n + 1) := by
      change E (jj (k n) + 1) ⊆ filledHull (E (k (n + 1)))
      rw [show jj (k n) + 1 = k (n + 1) from (hksucc n).symm]
      exact subset_filledHull (E (k (n + 1)))
    exact stepControl_mono i j H J (hcontrol (jj (k n))) hK hL
  · intro n x hx
    have hx' : x ∈ (filledHull (E (k n)))ᶜ := by
      change x ∈ (filledHull (E (k n)))ᶜ at hx
      exact hx
    constructor
    · change connectedComponentIn (filledHull (E (k n)))ᶜ x =
        connectedComponentIn (E (k n))ᶜ x
      exact component_after_filling (K := E (k n)) hx'
    · change ¬ IsCompact (closure (connectedComponentIn (filledHull (E (k n)))ᶜ x))
      exact component_after_filling_noncompact (K := E (k n)) hx'

end Poincare4D.ControlledFilledExhaustion
