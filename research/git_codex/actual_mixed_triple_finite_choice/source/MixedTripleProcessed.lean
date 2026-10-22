import MixedTripleChoiceTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMixedTripleFiniteChoice
open ActualMixedTripleExclusion

def processedMixedRegion {n : ℕ} (R : Set MixedTriple)
    (K : Fin n → Set MixedTriple) (k : ℕ) : Set MixedTriple :=
  R ∪ ⋃ i,{q | i.val<k ∧ q∈K i}

theorem processedMixedRegion_compact {n : ℕ} (R : Set MixedTriple)
    (hR : IsCompact R) (K : Fin n → Set MixedTriple)
    (hK : ∀ i, IsCompact (K i)) (k : ℕ) :
    IsCompact (processedMixedRegion R K k) := by
  apply hR.union
  apply isCompact_iUnion
  intro i
  by_cases h : i.val<k
  · have he : {q : MixedTriple | i.val<k ∧ q∈K i}=K i := by
      ext q
      simp only [h,true_and,mem_ofPred_eq]
    rw [he]
    exact hK i
  · simp only [h,false_and,ofPred_false,isCompact_empty]

@[simp] theorem processedMixedRegion_zero {n : ℕ} (R : Set MixedTriple)
    (K : Fin n → Set MixedTriple) : processedMixedRegion R K 0=R := by
  simp only [processedMixedRegion,Nat.not_lt_zero,false_and,ofPred_false,
    iUnion_empty,union_empty]

theorem processedMixedRegion_next_subset {n : ℕ} (R : Set MixedTriple)
    (K : Fin n → Set MixedTriple) (i : Fin n) :
    processedMixedRegion R K (i.val+1)⊆processedMixedRegion R K i.val ∪ K i := by
  intro q hq
  rcases hq with hq | hq
  · exact Or.inl (Or.inl hq)
  · obtain ⟨j,hj,hq⟩ := mem_iUnion.mp hq
    by_cases hji : j=i
    · subst j
      exact Or.inr hq
    · have hij : j.val < i.val := by
        have hne : j.val≠i.val := fun h=>hji (Fin.ext h)
        omega
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j,hij,hq⟩))

theorem processedMixedRegion_full {n : ℕ} (R : Set MixedTriple)
    (K : Fin n → Set MixedTriple) :
    processedMixedRegion R K n=R ∪ ⋃ i,K i := by
  ext q
  simp only [processedMixedRegion,mem_union,mem_iUnion,mem_ofPred_eq]
  constructor
  · rintro (h | ⟨i,_,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i,h⟩
  · rintro (h | ⟨i,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i,i.isLt,h⟩

end Poincare4D.ActualMixedTripleFiniteChoice
