import FixedSheetFiniteChoiceTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFixedSheetFiniteChoice
open ActualFixedSheetTransverseStep

/-- The residual and exactly the already processed mixed cores. -/
def processedMixedRegion {n : ℕ} (R : Set MixedSpace)
    (A : Fin n → Set MixedSpace) (k : ℕ) : Set MixedSpace :=
  R ∪ ⋃ i, {p | i.val < k ∧ p ∈ A i}

theorem processedMixedRegion_compact {n : ℕ} (R : Set MixedSpace) (hR : IsCompact R)
    (A : Fin n → Set MixedSpace) (hA : ∀ i, IsCompact (A i)) (k : ℕ) :
    IsCompact (processedMixedRegion R A k) := by
  apply hR.union
  apply isCompact_iUnion
  intro i
  by_cases hi : i.val < k
  · simpa [hi] using hA i
  · simp only [hi, false_and, ofPred_false, isCompact_empty]

theorem processedMixedRegion_zero {n : ℕ} (R : Set MixedSpace)
    (A : Fin n → Set MixedSpace) : processedMixedRegion R A 0 = R := by
  simp only [processedMixedRegion, Nat.not_lt_zero, false_and, ofPred_false,
    iUnion_empty, union_empty]

theorem processedMixedRegion_length {n : ℕ} (R : Set MixedSpace)
    (A : Fin n → Set MixedSpace) : processedMixedRegion R A n = R ∪ ⋃ i, A i := by
  change R ∪ (⋃ i, {p | i.val < n ∧ p ∈ A i}) = R ∪ ⋃ i, A i
  congr 1
  apply iUnion_congr
  intro i
  simp only [i.isLt, true_and, ofPred_mem_eq]

/-- Keep the literal source chart: every whole new core lies inside it. -/
theorem processedMixedRegion_next_subset {n : ℕ}
    (R : Set MixedSpace) (A : Fin n → Set MixedSpace) (i : Fin n)
    (V P : Set MixedSpace) (hAV : A i ⊆ V) (hVP : closure V ⊆ P) :
    processedMixedRegion R A (i.val+1) ⊆
      processedMixedRegion R A i.val ∪ (V ∩ P) := by
  intro p hp
  rcases hp with hp | hp
  · exact Or.inl (Or.inl hp)
  obtain ⟨j, hj, hpA⟩ := mem_iUnion.mp hp
  by_cases hjold : j.val < i.val
  · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hjold, hpA⟩))
  · have hji : j = i := Fin.ext (by omega)
    subst j
    exact Or.inr ⟨hAV hpA, hVP (subset_closure (hAV hpA))⟩

end Poincare4D.ActualFixedSheetFiniteChoice
