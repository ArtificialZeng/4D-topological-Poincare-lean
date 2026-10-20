import FilledHullDefs
import CompactHoleFrontier
import CompactComponentFrontierCover

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.FilledCompactHull
open CompactHoleFrontier CompactComponentFrontierCover

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyConnectedSpace X] [ConnectedSpace X] [WeaklyLocallyCompactSpace X]

/-- All compact holes lie in a single compact set, including those which
escape the initial compact neighborhood. The boundary-component cover is
finite and uses actual components of the original complement. -/
theorem isCompact_filledHull_of_nonempty {K : Set X} (hK : IsCompact K)
    (hKn : K.Nonempty) : IsCompact (filledHull K) := by
  classical
  obtain ⟨L,hL,hKL⟩ := exists_compact_superset hK
  have hFr : IsCompact (frontier L) := hL.of_isClosed_subset isClosed_frontier (by
    intro x hx
    exact hL.isClosed.closure_eq ▸ hx.1)
  have hFrK : frontier L ⊆ Kᶜ := by
    intro x hx hxK
    exact hx.2 (hKL hxK)
  obtain ⟨s,_,hcover⟩ := exists_finset_component_cover hK.isClosed.isOpen_compl hFr hFrK
  let t : Finset X := s.filter (fun z=>IsCompact (closure (connectedComponentIn Kᶜ z)))
  have ht : ∀z∈t, IsCompact (closure (connectedComponentIn Kᶜ z)) := by
    intro z hz
    exact (Finset.mem_filter.mp hz).2
  have hbound : IsCompact (L ∪ ⋃z∈t, closure (connectedComponentIn Kᶜ z)) :=
    hL.union (t.isCompact_biUnion ht)
  apply hbound.of_isClosed_subset (filledHull_isClosed hK.isClosed)
  intro x hx
  by_cases hxL : x∈L
  · exact Or.inl hxL
  · have hxK : x∈Kᶜ := fun hxK=>hxL (interior_subset (hKL hxK))
    have hnot : ¬ connectedComponentIn Kᶜ x ⊆ L := by
      intro hs
      exact hxL (hs (mem_connectedComponentIn hxK))
    obtain ⟨z,hzx,hzFr⟩ := component_meets_outer_frontier hK.isClosed hKn hL.isClosed hKL hxK hnot
    obtain ⟨y,hy⟩ := mem_iUnion.mp (hcover hzFr)
    obtain ⟨hys,hzy⟩ := mem_iUnion.mp hy
    have hxy : connectedComponentIn Kᶜ x=connectedComponentIn Kᶜ y :=
      (connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm
    have hycompact : IsCompact (closure (connectedComponentIn Kᶜ y)) := by
      rw [←hxy]
      exact hx
    refine Or.inr (mem_iUnion.mpr ⟨y,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hys,hycompact⟩,?_⟩⟩)
    rw [←hxy]
    exact subset_closure (mem_connectedComponentIn hxK)

omit [T2Space X] [WeaklyLocallyCompactSpace X] in
/-- The empty compactum is handled honestly even when the ambient space is
compact: then its sole complementary component is absorbed, giving all X. -/
theorem isCompact_filledHull_empty : IsCompact (filledHull (∅ : Set X)) := by
  by_cases hX : IsCompact (univ : Set X)
  · apply hX.of_isClosed_subset (filledHull_isClosed isClosed_empty)
    exact subset_univ _
  · have he : filledHull (∅ : Set X)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      apply hX
      simpa only [filledHull, mem_ofPred_eq, compl_empty, connectedComponentIn_univ,
        PreconnectedSpace.connectedComponent_eq_univ, closure_univ] using hx
    rw [he]
    exact isCompact_empty

/-- Filling all relatively compact complementary components of an arbitrary
compactum in a connected locally connected locally compact Hausdorff space
again gives a compactum. No compactness of the desired hull is an input. -/
theorem isCompact_filledHull {K : Set X} (hK : IsCompact K) :
    IsCompact (filledHull K) := by
  by_cases hKn : K.Nonempty
  · exact isCompact_filledHull_of_nonempty hK hKn
  · have he : K=∅ := not_nonempty_iff_eq_empty.mp hKn
    rw [he]
    exact isCompact_filledHull_empty

/-- Exact compact end cleanup: every surviving actual complementary component
is the SAME old component and has noncompact closure. This does not assert
smoothness or regularity of the new frontier. -/
theorem compact_filledHull_cleanup {K : Set X} (hK : IsCompact K) :
    IsCompact (filledHull K) ∧ K⊆filledHull K ∧
      ∀x∈(filledHull K)ᶜ,
        connectedComponentIn (filledHull K)ᶜ x=connectedComponentIn Kᶜ x ∧
        ¬IsCompact (closure (connectedComponentIn (filledHull K)ᶜ x)) :=
  ⟨isCompact_filledHull hK,subset_filledHull K,fun _ hx=>
    ⟨component_after_filling hx,component_after_filling_noncompact hx⟩⟩

end Poincare4D.FilledCompactHull
