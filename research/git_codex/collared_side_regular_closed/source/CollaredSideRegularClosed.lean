import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Basic

noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace Poincare4D.CollaredSideRegularClosed

abbrev CollarTime := Ico (0 : ℝ) 1

def zeroTime : CollarTime := ⟨0, by norm_num, by norm_num⟩

def positiveClock (n : ℕ) : CollarTime :=
  ⟨(1 / 2 : ℝ) / ((n : ℝ) + 1), by
    constructor
    · positivity
    · have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hb : (1 / 2 : ℝ) / ((n : ℝ) + 1) ≤ 1 / 2 :=
        (div_le_iff₀ (by positivity)).2 (by nlinarith)
      linarith⟩

theorem positiveClock_pos (n : ℕ) : (0 : ℝ) < positiveClock n := by
  dsimp [positiveClock]
  positivity

theorem positiveClock_tendsto : Tendsto positiveClock atTop (𝓝 zeroTime) := by
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun n : ℕ => (1 / 2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)
  simpa only [div_eq_mul_inv, one_mul, mul_zero] using
    (tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))

variable {W : Type*} [TopologicalSpace W] {A : Set W}

/-- A genuine positive collar approaches each ORIGINAL boundary point through
the ambient interior of the same closed side. No open-image premise is needed. -/
theorem frontier_subset_closure_interior (_hA : IsClosed A)
    (c : C(frontier A × CollarTime, A))
    (hzero : ∀ b : frontier A, (c (b, zeroTime) : W) = b.val)
    (hboundary : ∀ q, (c q : W) ∈ frontier A ↔ (q.2 : ℝ) = 0) :
    frontier A ⊆ closure (interior A) := by
  intro x hx
  let b : frontier A := ⟨x, hx⟩
  have hi : ∀ n : ℕ, (c (b, positiveClock n) : W) ∈ interior A := by
    intro n
    by_contra hnot
    have hf : (c (b, positiveClock n) : W) ∈ frontier A := by
      exact (mem_frontier_iff_notMem_interior (c (b, positiveClock n)).property).mpr hnot
    exact (ne_of_gt (positiveClock_pos n)) ((hboundary _).mp hf)
  have hc : Tendsto (fun n : ℕ => (c (b, positiveClock n) : W)) atTop (𝓝 x) := by
    have hh := ((continuous_subtype_val.comp c.continuous).tendsto (b, zeroTime)).comp
      (tendsto_const_nhds.prodMk_nhds positiveClock_tendsto)
    change Tendsto (fun n : ℕ => (c (b, positiveClock n) : W)) atTop
      (𝓝 (c (b, zeroTime) : W)) at hh
    rw [hzero b] at hh
    exact hh
  exact mem_closure_of_tendsto hc (Eventually.of_forall hi)

/-- Collared closed sides are regular closed. This is needed before replacing
the side by its closed complement in an ambient bicollar construction. -/
theorem closure_interior_eq (hA : IsClosed A)
    (c : C(frontier A × CollarTime, A))
    (hzero : ∀ b : frontier A, (c (b, zeroTime) : W) = b.val)
    (hboundary : ∀ q, (c q : W) ∈ frontier A ↔ (q.2 : ℝ) = 0) :
    closure (interior A) = A := by
  apply subset_antisymm (closure_minimal interior_subset hA)
  intro x hx
  by_cases hi : x ∈ interior A
  · exact subset_closure hi
  · apply frontier_subset_closure_interior hA c hzero hboundary
    rw [frontier, hA.closure_eq]
    exact ⟨hx, hi⟩

/-- The outside closed side has exactly the same frontier, rather than a
potentially smaller regularization of it. -/
theorem opposite_frontier_eq (hA : IsClosed A)
    (c : C(frontier A × CollarTime, A))
    (hzero : ∀ b : frontier A, (c (b, zeroTime) : W) = b.val)
    (hboundary : ∀ q, (c q : W) ∈ frontier A ↔ (q.2 : ℝ) = 0) :
    frontier (closure Aᶜ) = frontier A := by
  rw [closure_compl, frontier_compl]
  rw [frontier, interior_interior, closure_interior_eq hA c hzero hboundary]
  rw [frontier, hA.closure_eq]

end Poincare4D.CollaredSideRegularClosed
