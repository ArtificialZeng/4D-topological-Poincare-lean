import Mathlib.Topology.Separation.Hausdorff

noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.FiniteCompactOpenSeparation

/-- A finite pairwise disjoint family of compact sets in a Hausdorff space
admits pairwise disjoint open neighborhoods subordinate to prescribed open sets.
The construction is valid also for empty and singleton index types. -/
theorem exists_pairwise_disjoint_open
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {I : Type*} [Finite I] (K O : I → Set X)
    (hK : ∀ i, IsCompact (K i))
    (hdis : Pairwise fun i j => Disjoint (K i) (K j))
    (hO : ∀ i, IsOpen (O i)) (hKO : ∀ i, K i ⊆ O i) :
    ∃ V : I → Set X, (∀ i, IsOpen (V i)) ∧
      (∀ i, K i ⊆ V i) ∧ (∀ i, V i ⊆ O i) ∧
      Pairwise fun i j => Disjoint (V i) (V j) := by
  classical
  have hp : ∀ i j : I, ∃ U V : Set X,
      IsOpen U ∧ IsOpen V ∧ K i ⊆ U ∧ K j ⊆ V ∧
      (i ≠ j → Disjoint U V) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ,
        subset_univ _, subset_univ _, fun h => (h hij).elim⟩
    · rcases SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hdis hij) with
        ⟨U, V, hU, hV, hKU, hKV, hUV⟩
      exact ⟨U, V, hU, hV, hKU, hKV, fun _ => hUV⟩
  choose A B hA hB hKA hKB hAB using hp
  let V : I → Set X := fun i => O i ∩ (⋂ j, A i j) ∩ (⋂ j, B j i)
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ((hO i).inter (isOpen_iInter_of_finite fun j => hA i j)).inter
      (isOpen_iInter_of_finite fun j => hB j i)
  · intro i x hx
    exact ⟨⟨hKO i hx, mem_iInter.mpr fun j => hKA i j hx⟩,
      mem_iInter.mpr fun j => hKB j i hx⟩
  · intro i x hx
    exact hx.1.1
  · intro i j hij
    exact (hAB i j hij).mono
      (fun _ hx => mem_iInter.mp hx.1.2 j)
      (fun _ hx => mem_iInter.mp hx.2 i)

end Poincare4D.FiniteCompactOpenSeparation
