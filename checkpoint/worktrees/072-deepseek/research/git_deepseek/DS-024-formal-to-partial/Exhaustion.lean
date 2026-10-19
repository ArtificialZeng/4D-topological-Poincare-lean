import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Compactness.Compact
open Set
abbrev E4 := EuclideanSpace ℝ (Fin 4)
theorem exists_puncture_exhaustion {M : Type*} [MetricSpace M] [CompactSpace M] (p : M) :
    ∃ K : ℕ → Set ({p}ᶜ : Set M), (∀ n, IsCompact (K n)) ∧ Monotone K ∧
      (⋃ n, K n = univ) := by
  refine ⟨fun n => {x : ({p}ᶜ : Set M) | 1 / ((n : ℝ) + 1) ≤ dist (x : M) p}, ?_, ?_, ?_⟩
  · intro n
    have hclosed : IsClosed {y : M | 1 / ((n : ℝ) + 1) ≤ dist y p} :=
      isClosed_le continuous_const (continuous_id.dist continuous_const)
    have himg : (Subtype.val '' {x : ({p}ᶜ : Set M) | 1 / ((n : ℝ) + 1) ≤ dist (x : M) p})
        = {y : M | 1 / ((n : ℝ) + 1) ≤ dist y p} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy
        have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
        have hne : y ≠ p := by
          intro h
          subst h
          simp at hy
          linarith
        exact ⟨⟨y, hne⟩, hy, rfl⟩
    rw [Subtype.isCompact_iff]
    rw [himg]
    exact hclosed.isCompact
  · intro m n hmn x hx
    simp only [mem_setOf_eq] at hx ⊢
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      apply one_div_le_one_div_of_le
      · positivity
      · exact_mod_cast Nat.succ_le_succ hmn
    linarith
  · ext x
    simp only [mem_iUnion, mem_setOf_eq, mem_univ, iff_true]
    by_contra h
    push_neg at h
    have hx0 : dist (x : M) p = 0 := by
      have hle : dist (x : M) p ≤ 0 := by
        by_contra hpos
        push_neg at hpos
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        exact absurd (h n) (not_lt.mpr (le_of_lt hn))
      linarith [dist_nonneg (x := (x : M)) (y := p)]
    exact x.2 (dist_eq_zero.mp hx0)
