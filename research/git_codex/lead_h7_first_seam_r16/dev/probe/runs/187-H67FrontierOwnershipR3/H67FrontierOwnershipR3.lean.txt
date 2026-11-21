import H67EndpointClocksR3

/-! Local finiteness forces a second owner at every ambient frontier point.
Off the side, incidence then decides the direction of the handoff. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
namespace Poincare4D.H67.R3

open Section10Skeleton Section10H6 H7S

variable {P : Type} [TopologicalSpace P] [T2Space P] {U : Opens P}

theorem frontier_has_other_owner (S : ChunkSystem U) (i : ℕ) {x : W U}
    (hx : x ∈ frontier (S.Z i).carrier) : ∃ j, j ≠ i ∧ x ∈ (S.Z j).carrier := by
  by_contra hn
  let others (j : ℕ) : Set (W U) := {z | j ≠ i ∧ z ∈ (S.Z j).carrier}
  have hfinite : LocallyFinite others := S.locallyFinite.subset (fun _ _ h => h.2)
  have hclosed : IsClosed (⋃ j, others j) := by
    apply hfinite.isClosed_iUnion
    intro j
    by_cases e : j = i
    · simpa [others, e] using (isClosed_empty : IsClosed (∅ : Set (W U)))
    · simpa [others, e] using (S.Z j).compact.isClosed
  have hmem : x ∈ (⋃ j, others j)ᶜ := by
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact hn ⟨j,hj⟩
  have hsub : (⋃ j, others j)ᶜ ⊆ (S.Z i).carrier := by
    intro z hz
    obtain ⟨j,hj⟩ := S.cover z
    by_cases e : j = i
    · exact e ▸ hj
    · exact (hz (mem_iUnion.mpr ⟨j,e,hj⟩)).elim
  have hi := mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hclosed.isOpen_compl.mem_nhds hmem) hsub)
  exact hx.2 hi

/-- Only off-side odd starts and non-top even endpoints need this read. -/
structure FrontierEndpointRead (S : ChunkSystem U) : Prop where
  odd_start : ∀ j, j % 2 ≠ 0 → ∀ y : (S.Z j).lower,
    y ∉ bottomPiece S j → y.val ∉ (S.Z j).side → y.val ∈ frontier (S.Z j).carrier
  even_exit : ∀ i, i % 2 = 0 → ∀ x : W U, x ∈ (S.Z i).upper →
    x.val.2 ≠ 1 → x ∉ (S.Z i).side → x ∈ frontier (S.Z i).carrier

structure SideEndpointOwners (S : ChunkSystem U) : Prop where
  odd_root : ∀ j, j % 2 ≠ 0 → ∀ y : (S.Z j).lower,
    y ∉ bottomPiece S j → y.val ∈ (S.Z j).side →
    ∃ i : FirstLayer, y ∈ Incoming (S.Z i.val) (S.Z j)
  even_exit : ∀ i, i % 2 = 0 → ∀ x : W U, x ∈ (S.Z i).upper →
    x.val.2 ≠ 1 → x ∈ (S.Z i).side → ∃ j, x ∈ (S.Z j).lower

theorem endpoint_owners_of_frontier (raw : ChunkSystem U)
    (inc : H7S.R3.ExchangedSeamIncidence raw.Z)
    (frontierRead : FrontierEndpointRead (H7S.R3.flowSystem raw))
    (sides : SideEndpointOwners (H7S.R3.flowSystem raw)) :
    OddRootSourcesLeaf (H7S.R3.flowSystem raw) ∧
      EvenNonTopHasExit (H7S.R3.flowSystem raw) := by
  let S := H7S.R3.flowSystem raw
  have face : ∀ i j, i ≠ j → FaceIncidence (S.Z i) (S.Z j) :=
    H7S.R3.oriented_faceIncidence_all raw.Z inc
  constructor
  · intro j jodd y
    by_cases hb : y ∈ bottomPiece S j
    · exact Or.inl hb
    · right
      by_cases hs : y.val ∈ (S.Z j).side
      · exact sides.odd_root j jodd y hb hs
      · obtain ⟨i,ne,hi⟩ := frontier_has_other_owner S j (frontierRead.odd_start j jodd y hb hs)
        have hj := (S.Z j).lower_in y.property
        rcases face i j ne ⟨hi,hj⟩ with (⟨hu,_⟩ | ⟨_,hw⟩) | ⟨_,hjSide⟩
        · have nside : y.val ∉ (S.Z i).side ∩ (S.Z j).side := fun h => hs h.2
          have he := (H7S.R3.flowCrossing_parity inc i j y.val hu y.property nside).1
          exact ⟨⟨i,he⟩,hu⟩
        · exact ((S.certificate j).ends_disjoint.notMem_of_mem_left y.property hw).elim
        · exact (hs hjSide).elim
  · intro i ieven x hu htop
    by_cases hs : x ∈ (S.Z i).side
    · exact sides.even_exit i ieven x hu htop hs
    · obtain ⟨j,ne,hj⟩ := frontier_has_other_owner S i (frontierRead.even_exit i ieven x hu htop hs)
      have hi := (S.Z i).upper_in hu
      rcases face i j ne.symm ⟨hi,hj⟩ with (⟨_,hl⟩ | ⟨hl,_⟩) | ⟨hiSide,_⟩
      · exact ⟨j,hl⟩
      · exact ((S.certificate i).ends_disjoint.notMem_of_mem_left hl hu).elim
      · exact (hs hiSide).elim

end Poincare4D.H67.R3
