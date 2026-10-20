-- DS-152: cofinal compact cuts, strict compact exhaustion, and closed shells.
--
-- This is a generic topology producer, not a manifold or local-flatness
-- result.  Starting from closed sets `A n` whose complements have compact
-- closures and the escape condition that every compact set is disjoint from
-- some `A n`, it produces the literal cuts `closure ((A n)ᶜ)`, a strictly
-- cofinal sequence of original indices, the resulting exact
-- `CompactExhaustion`, and closed compact shells.  No local compactness,
-- manifold, nesting-in-interior or supplied exhaustions are assumed.
import Mathlib.Topology.Compactness.SigmaCompact

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000

open Set Function Topology TopologicalSpace

namespace Poincare4D.CofinalCompactCuts

variable {X : Type*} [TopologicalSpace X]
variable {A : ℕ → Set X}

/-! ## Compact cuts -/

/-- The compact cut attached to `A n`: the closure of the complement of `A n`. -/
def cut (A : ℕ → Set X) (n : ℕ) : Set X := closure ((A n)ᶜ)

/-- Exact defining formula for a cut. -/
theorem cut_eq_closure (n : ℕ) : cut A n = closure ((A n)ᶜ) := rfl

/-- Literal membership formula for a cut. -/
@[simp] theorem mem_cut_iff (x : X) (n : ℕ) :
    x ∈ cut A n ↔ x ∈ closure ((A n)ᶜ) := Iff.rfl

/-- Every cut is compact, exactly as supplied by `hcompact`. -/
theorem cut_compact (hcompact : ∀ n, IsCompact (closure ((A n)ᶜ))) (n : ℕ) :
    IsCompact (cut A n) :=
  hcompact n

/-- Cuts are monotone in their index: an antitone `A` reverses inclusions and
closure preserves the resulting complement inclusion. -/
theorem cut_monotone (hanti : Antitone A) : Monotone (cut A) := by
  intro m n hmn x hx
  exact closure_mono (compl_subset_compl.mpr (hanti hmn)) hx

/-! ## Compact sets lie in the interior of a cut -/

/-- Every compact set is contained in the interior of some cut.  The escape
condition gives an `A n` disjoint from the compact set, so the set lies in the
open complement `(A n)ᶜ`; this open set is the interior of the cut. -/
theorem exists_subset_interior_cut
    (hclosed : ∀ n, IsClosed (A n))
    (hescape : ∀ C : Set X, IsCompact C → ∃ n, Disjoint C (A n))
    {C : Set X} (hC : IsCompact C) :
    ∃ n, C ⊆ interior (cut A n) := by
  obtain ⟨n, hdisj⟩ := hescape C hC
  refine ⟨n, ?_⟩
  have hCsub : C ⊆ (A n)ᶜ := fun x hx => disjoint_left.mp hdisj hx
  have hCsub' : C ⊆ interior ((A n)ᶜ) := by
    rw [(hclosed n).isOpen_compl.interior_eq]
    exact hCsub
  exact hCsub'.trans (interior_mono subset_closure)

/-- Every point lies in some cut.  Apply the escape condition to the compact
singleton `{x}`. -/
theorem exists_mem_cut
    (hescape : ∀ C : Set X, IsCompact C → ∃ n, Disjoint C (A n))
    (x : X) : ∃ n, x ∈ cut A n := by
  obtain ⟨n, hdisj⟩ := hescape {x} isCompact_singleton
  refine ⟨n, ?_⟩
  apply subset_closure
  intro hxA
  exact disjoint_left.mp hdisj (by simp) hxA

/-! ## Strictly increasing cuts -/

/-- For every index there is a strictly larger index whose cut contains the
previous cut in its interior. -/
theorem exists_strict_cut_subset_interior
    (hclosed : ∀ n, IsClosed (A n))
    (hcompact : ∀ n, IsCompact (closure ((A n)ᶜ)))
    (hanti : Antitone A)
    (hescape : ∀ C : Set X, IsCompact C → ∃ n, Disjoint C (A n))
    (n : ℕ) :
    ∃ m, n < m ∧ cut A n ⊆ interior (cut A m) := by
  obtain ⟨q, hq⟩ :=
    exists_subset_interior_cut (A := A) hclosed hescape (cut_compact hcompact n)
  refine ⟨max (n + 1) q, ?_, ?_⟩
  · exact lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_max_left (n + 1) q)
  · exact hq.trans (interior_mono (cut_monotone hanti (Nat.le_max_right (n + 1) q)))

/-! ## The strictly cofinal cut sequence -/

/-- Recursive selection of the cofinal index sequence.  It starts at `0` and
chooses every successor by `exists_strict_cut_subset_interior`. -/
noncomputable def strictCutSeq (A : ℕ → Set X)
    (step : ∀ n, ∃ m, n < m ∧ cut A n ⊆ interior (cut A m)) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Classical.choose (step (strictCutSeq A step n))

/-- The sequence starts at index `0`. -/
theorem strictCutSeq_zero (A : ℕ → Set X)
    (step : ∀ n, ∃ m, n < m ∧ cut A n ⊆ interior (cut A m)) :
    strictCutSeq A step 0 = 0 := rfl

/-- Unfolding the successor selected from the strict-cut step. -/
theorem strictCutSeq_succ (A : ℕ → Set X)
    (step : ∀ n, ∃ m, n < m ∧ cut A n ⊆ interior (cut A m)) (n : ℕ) :
    strictCutSeq A step (n + 1) =
      Classical.choose (step (strictCutSeq A step n)) := rfl

/-- Consecutive selected indices strictly increase. -/
theorem strictCutSeq_lt_succ (A : ℕ → Set X)
    (step : ∀ n, ∃ m, n < m ∧ cut A n ⊆ interior (cut A m)) (n : ℕ) :
    strictCutSeq A step n < strictCutSeq A step (n + 1) := by
  rw [strictCutSeq_succ]
  exact (Classical.choose_spec (step (strictCutSeq A step n))).1

/-- The selected index sequence is strictly monotone. -/
theorem strictCutSeq_strictMono (A : ℕ → Set X)
    (step : ∀ n, ∃ m, n < m ∧ cut A n ⊆ interior (cut A m)) :
    StrictMono (strictCutSeq A step) :=
  strictMono_nat_of_lt_succ (strictCutSeq_lt_succ A step)

/-- Each cut is contained in the interior of the next selected cut. -/
theorem strictCutSeq_subset_interior (A : ℕ → Set X)
    (step : ∀ n, ∃ m, n < m ∧ cut A n ⊆ interior (cut A m)) (n : ℕ) :
    cut A (strictCutSeq A step n) ⊆
      interior (cut A (strictCutSeq A step (n + 1))) := by
  rw [strictCutSeq_succ]
  exact (Classical.choose_spec (step (strictCutSeq A step n))).2

/-- The selected index sequence is cofinal: its `n`-th value is at least `n`. -/
theorem strictCutSeq_le (A : ℕ → Set X)
    (step : ∀ n, ∃ m, n < m ∧ cut A n ⊆ interior (cut A m)) (n : ℕ) :
    n ≤ strictCutSeq A step n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
      have hlt := strictCutSeq_lt_succ A step n
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt)

/-- The exact compact exhaustion whose `n`-th set is the original cut at the
selected index `strictCutSeq A step n`. -/
noncomputable def strictCutExhaustion
    (hcompact : ∀ n, IsCompact (closure ((A n)ᶜ)))
    (hanti : Antitone A)
    (hescape : ∀ C : Set X, IsCompact C → ∃ n, Disjoint C (A n))
    (step : ∀ n, ∃ m, n < m ∧ cut A n ⊆ interior (cut A m)) :
    CompactExhaustion X where
  toFun n := cut A (strictCutSeq A step n)
  isCompact' n := cut_compact hcompact (strictCutSeq A step n)
  subset_interior_succ' n := strictCutSeq_subset_interior A step n
  iUnion_eq' := by
    ext x
    constructor
    · intro _
      exact mem_univ x
    · intro _
      obtain ⟨n, hx⟩ := exists_mem_cut (A := A) hescape x
      have hle : n ≤ strictCutSeq A step n := strictCutSeq_le A step n
      exact mem_iUnion.mpr ⟨n, cut_monotone hanti hle hx⟩

/-- **Checkpoint 2.**  There is a strictly increasing cofinal sequence of
original indices, starting at `0`, such that the literal cuts at those indices
are exactly a `CompactExhaustion`.  The sequence is built by recursion from the
strict-cut step, so the exhaustion is not chosen independently. -/
theorem exists_strict_compact_cut_exhaustion
    (hclosed : ∀ n, IsClosed (A n))
    (hcompact : ∀ n, IsCompact (closure ((A n)ᶜ)))
    (hanti : Antitone A)
    (hescape : ∀ C : Set X, IsCompact C → ∃ n, Disjoint C (A n)) :
    ∃ f : ℕ → ℕ, f 0 = 0 ∧ StrictMono f ∧
      ∃ E : CompactExhaustion X, ∀ n, E n = cut A (f n) := by
  let step : ∀ n, ∃ m, n < m ∧ cut A n ⊆ interior (cut A m) :=
    fun n => exists_strict_cut_subset_interior hclosed hcompact hanti hescape n
  let f : ℕ → ℕ := strictCutSeq A step
  let E : CompactExhaustion X := strictCutExhaustion hcompact hanti hescape step
  refine ⟨f, ?_, ?_, E, ?_⟩
  · exact strictCutSeq_zero A step
  · exact strictCutSeq_strictMono A step
  · intro n
    rfl

/-! ## Actual closed shells -/

/-- The closed shell bounded by `A m` and the interior of `A n`. -/
def shell (A : ℕ → Set X) (m n : ℕ) : Set X := A m \ interior (A n)

/-- Exact defining formula for a shell. -/
theorem shell_eq (m n : ℕ) : shell A m n = A m \ interior (A n) := rfl

/-- Literal membership formula for a shell. -/
@[simp] theorem mem_shell_iff (x : X) (m n : ℕ) :
    x ∈ shell A m n ↔ x ∈ A m ∧ x ∉ interior (A n) := Iff.rfl

/-- A shell lies in its outer set `A m`. -/
theorem shell_subset (m n : ℕ) : shell A m n ⊆ A m := sdiff_subset

/-- A shell lies in the literal compact cut `cut A n`: its complement of the
interior is exactly `closure ((A n)ᶜ)`. -/
theorem shell_subset_cut (m n : ℕ) : shell A m n ⊆ cut A n := by
  intro x hx
  have hx' : x ∈ (interior (A n))ᶜ := hx.2
  rw [← closure_compl] at hx'
  exact hx'

/-- Shells are closed under `hclosed`. -/
theorem shell_closed (hclosed : ∀ n, IsClosed (A n)) (m n : ℕ) :
    IsClosed (shell A m n) :=
  (hclosed m).sdiff isOpen_interior

/-- **Checkpoint 3.**  Shells are compact for all indices: each shell is a
closed subset of the actual compact cut `cut A n`. -/
theorem shell_compact
    (hclosed : ∀ n, IsClosed (A n))
    (hcompact : ∀ n, IsCompact (closure ((A n)ᶜ)))
    (m n : ℕ) :
    IsCompact (shell A m n) :=
  (cut_compact hcompact n).of_isClosed_subset (shell_closed hclosed m n)
    (shell_subset_cut m n)
