import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Sets.Opens

open Set Filter

/-- If a family of sets is locally finite, its preimages under an open embedding form a locally
finite family (in the domain). -/
theorem LocallyFinite.preimage_openEmbedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Type*} {f : ι → Set Y} (hLF : LocallyFinite f) {u : X → Y}
    (hu : Topology.IsOpenEmbedding u) :
    LocallyFinite (fun i => u ⁻¹' f i) := by
  intro x
  obtain ⟨O, hO, hfin⟩ := hLF (u x)
  -- Shrink the neighbourhood of `u x` to an open one, so its preimage is open as well.
  obtain ⟨O', hO'O, hO'open, huxO'⟩ := mem_nhds_iff.mp hO
  refine ⟨u ⁻¹' O', (hO'open.preimage hu.continuous).mem_nhds huxO', ?_⟩
  -- A point `y` of the preimage yields the point `u y` of `f i ∩ O`.
  exact hfin.subset fun i ⟨y, hy, hyO'⟩ => ⟨u y, hy, hO'O hyO'⟩

/-- A locally finite family of sets is carried to a locally finite family by a homeomorphism. -/
theorem LocallyFinite.image_homeomorph' {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Type*} {f : ι → Set X} (hLF : LocallyFinite f) (S : X ≃ₜ Y) :
    LocallyFinite (fun i => S '' f i) := by
  have h : LocallyFinite (fun i => S.symm ⁻¹' f i) :=
    hLF.preimage_openEmbedding (u := S.symm) (f := f) S.symm.isOpenEmbedding
  simpa only [Homeomorph.image_eq_preimage_symm] using h
