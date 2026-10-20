import Mathlib.Topology.Separation.Hausdorff

/-!
# Disjoint open neighborhoods of a finite disjoint compact family

Only the Hausdorff axiom is used: each compact set is separated from the finite
union of all the other compact sets, and a finite intersection makes these
separations hold simultaneously.  Intersecting with the prescribed open set
then keeps every neighborhood inside that set.
-/

open Set

namespace Poincare4D.FiniteCompactNeighborhoods

/-- A finite pairwise disjoint compact family in a Hausdorff space has pairwise
disjoint open neighborhoods inside any open set containing the family. -/
theorem exists_pairwise_disjoint_open_neighborhoods
    {ι X : Type*} [Finite ι] [TopologicalSpace X] [T2Space X]
    {D : Set X} (K : ι → Set X) (hD : IsOpen D)
    (hK : ∀ i, IsCompact (K i)) (hKD : ∀ i, K i ⊆ D)
    (hdisj : Pairwise fun i j => Disjoint (K i) (K j)) :
    ∃ V : ι → Set X,
      (∀ i, IsOpen (V i) ∧ K i ⊆ V i ∧ V i ⊆ D) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) := by
  classical
  let L : ι → Set X := fun i => ⋃ (j : ι) (_ : j ≠ i), K j
  have hL : ∀ i, IsCompact (L i) := by
    intro i
    exact isCompact_iUnion fun j => isCompact_iUnion fun _ => hK j
  have hKL : ∀ i, Disjoint (K i) (L i) := by
    intro i
    apply Set.disjoint_left.2
    intro x hx hxL
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.1 hxL
    obtain ⟨hji, hxj⟩ := Set.mem_iUnion.1 hxj
    exact Set.disjoint_left.1 (hdisj hji.symm) hx hxj
  have hsep : ∀ i, SeparatedNhds (K i) (L i) := fun i =>
    SeparatedNhds.of_isCompact_isCompact (hK i) (hL i) (hKL i)
  choose U W hU hW hKU hLW hUW using hsep
  let V : ι → Set X := fun i => (U i ∩ ⋂ (j : ι) (_ : j ≠ i), W j) ∩ D
  refine ⟨V, ?_, ?_⟩
  · intro i
    refine ⟨(hU i |>.inter ?_).inter hD, ?_, ?_⟩
    · exact isOpen_iInter_of_finite fun j =>
        isOpen_iInter_of_finite fun _ => hW j
    · intro x hx
      refine ⟨⟨hKU i hx, ?_⟩, hKD i hx⟩
      exact Set.mem_iInter.2 fun j => Set.mem_iInter.2 fun hji =>
        hLW j (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨hji.symm, hx⟩⟩)
    · exact fun _ hx => hx.2
  · intro i j hij
    apply Set.disjoint_left.2
    intro x hxi hxj
    have hxUi : x ∈ U i := hxi.1.1
    have hxWi : x ∈ W i := Set.mem_iInter.1 (Set.mem_iInter.1 hxj.1.2 i) hij
    exact Set.disjoint_left.1 (hUW i) hxUi hxWi

end Poincare4D.FiniteCompactNeighborhoods
