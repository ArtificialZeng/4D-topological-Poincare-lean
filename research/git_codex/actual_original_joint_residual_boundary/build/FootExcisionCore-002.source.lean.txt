import ResidualBoundaryTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalResidualBoundary
open Set Function Filter Metric Topology

/-- Actual disjoint CLOSED carriers prevent every other deleted open foot
from cutting this carrier's boundary. Distinct centers alone would not suffice. -/
theorem disjoint_family_excision {α ι : Type} (A O : ι → Set α)
    (hO : ∀ i, O i⊆A i) (hD : Pairwise (fun i j => Disjoint (A i) (A j))) (i : ι) :
    A i\(⋃ j,O j)=A i\O i := by
  ext z
  constructor
  · rintro ⟨hz,hNot⟩
    exact ⟨hz,fun h => hNot (mem_iUnion.mpr ⟨i,h⟩)⟩
  · rintro ⟨hz,hNot⟩
    refine ⟨hz,?_⟩
    intro hU
    obtain ⟨j,hj⟩ := mem_iUnion.mp hU
    by_cases hij : i=j
    · subst j
      exact hNot hj
    · exact Set.disjoint_left.mp (hD hij) hz (hO j hj)

/-- The TWO within-self branches also require their own actual disjointness. -/
theorem disjoint_pair_excision {α : Type} {A B O P : Set α}
    (hD : Disjoint A B) (hO : O⊆A) (hP : P⊆B) :
    (A∪B)\(O∪P)=(A\O)∪(B\P) := by
  ext z
  constructor
  · rintro ⟨hzA|hzB,hNot⟩
    · exact Or.inl ⟨hzA,fun hz => hNot (Or.inl hz)⟩
    · exact Or.inr ⟨hzB,fun hz => hNot (Or.inr hz)⟩
  · rintro (⟨hzA,hNot⟩|⟨hzB,hNot⟩)
    · refine ⟨Or.inl hzA,?_⟩
      rintro (hzO|hzP)
      · exact hNot hzO
      · exact Set.disjoint_left.mp hD hzA (hP hzP)
    · refine ⟨Or.inr hzB,?_⟩
      rintro (hzO|hzP)
      · exact Set.disjoint_left.mp hD (hO hzO) hzB
      · exact hNot hzP

/-- Move actual open deletion through the literal whole-source preimage. -/
theorem excised_preimage {α β : Type} (f : α → β) (S U : Set α) (D : Set β) :
    (S\U)∩f ⁻¹' D=(S∩f ⁻¹' D)\U := by
  ext z
  simp only [mem_inter_iff,Set.mem_sdiff,mem_preimage]
  tauto

end Poincare4D.ActualOriginalResidualBoundary
#print axioms Poincare4D.ActualOriginalResidualBoundary.disjoint_family_excision
