import Mathlib.Topology.LocallyFinite
import Mathlib.Tactic
set_option autoImplicit false
open Set Topology

/-- A closed embedding preserves locally finite families of arbitrary sets. -/
theorem locallyFinite_image_closedEmbedding {X Y ι : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {g : X → Y}
    (hg : IsClosedEmbedding g) (A : ι → Set X) (hA : LocallyFinite A) :
    LocallyFinite (fun i => g '' A i) := by
  intro y
  by_cases hy : y ∈ range g
  · obtain ⟨x, rfl⟩ := hy
    obtain ⟨U, hxU, hfin⟩ := hA x
    obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp hxU
    refine ⟨(g '' Vᶜ)ᶜ, (hg.isClosedMap _ hV.isClosed_compl).isOpen_compl.mem_nhds ?_,
      hfin.subset ?_⟩
    · rintro ⟨z, hz, hzx⟩
      exact hz (hg.injective hzx ▸ hxV)
    · rintro i ⟨z, ⟨x', hxA, rfl⟩, hz⟩
      refine ⟨x', hxA, hVU ?_⟩
      by_contra h
      exact hz ⟨x', h, rfl⟩
  · refine ⟨(range g)ᶜ, hg.isClosed_range.isOpen_compl.mem_nhds hy, ?_⟩
    apply Set.finite_empty.subset
    rintro i ⟨z, ⟨x, hx, rfl⟩, hz⟩
    exact (hz (mem_range_self x)).elim

#print axioms locallyFinite_image_closedEmbedding
