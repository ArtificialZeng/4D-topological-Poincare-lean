import Poincare4D.SingularFiltration
import Poincare4D.RelationDefs
import Mathlib.Topology.Constructions.SumProd

/-!
The actual rectangle-neighborhood argument in Freedman's local replacement.
Compactness proves that a neighborhood of a single fiber rectangle contains
all fiber rectangles over a sufficiently small open base neighborhood. At a
regular value of either base map, the full relation contains that rectangle.
-/

namespace Poincare4D

open Set Topology
open scoped Topology

/-- Compact inverse images vary upper semicontinuously in the precise product
form needed for local replacement. No local trivialization is assumed. -/
theorem exists_open_fiber_rectangle_neighborhood
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactSpace X] [CompactSpace Y] [T2Space Z]
    {r : X → Z} {s : Y → Z} (hr : Continuous r) (hs : Continuous s)
    {N : Set (X × Y)} (hN : IsOpen N) {a : Z}
    (ha : (r ⁻¹' {a}) ×ˢ (s ⁻¹' {a}) ⊆ N) :
    ∃ V : Set Z, IsOpen V ∧ a ∈ V ∧ (r ⁻¹' V) ×ˢ (s ⁻¹' V) ⊆ N := by
  let f : X × Y → Z × Z := fun p => (r p.1, s p.2)
  have hf : Continuous f :=
    (hr.comp continuous_fst).prodMk (hs.comp continuous_snd)
  have hclosed : IsClosed (f '' Nᶜ) :=
    (hN.isClosed_compl.isCompact.image hf).isClosed
  have haa : (a, a) ∈ (f '' Nᶜ)ᶜ := by
    rintro ⟨⟨x, y⟩, hxy, heq⟩
    have hrx : r x = a := congrArg Prod.fst heq
    have hsy : s y = a := congrArg Prod.snd heq
    exact hxy (ha ⟨hrx, hsy⟩)
  obtain ⟨V, W, hV, haV, hW, haW, hVW⟩ :=
    mem_nhds_prod_iff'.mp (hclosed.isOpen_compl.mem_nhds haa)
  refine ⟨V ∩ W, hV.inter hW, ⟨haV, haW⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  by_contra hxy
  exact hVW ⟨hx.1, hy.2⟩ ⟨(x, y), hxy, rfl⟩

/-- A full relation over equal base values contains the whole fiber rectangle
when its target base fiber is a singleton. -/
theorem fiber_rectangle_subset_of_not_mem_singularValues
    {X Y Z : Type*} {r : X → Z} {s : Y → Z} {R : Relation X Y} {a : Z}
    (hbase : ∀ p ∈ R, r p.1 = s p.2)
    (hleft : ∀ x, ∃ y, (x, y) ∈ R) (ha : a ∉ SingularValues s) :
    (r ⁻¹' {a}) ×ˢ (s ⁻¹' {a}) ⊆ R := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  obtain ⟨y', hxy'⟩ := hleft x
  have hy' : s y' = a := (hbase (x, y') hxy').symm.trans hx
  have heq : y' = y := by
    by_contra hne
    exact ha ⟨y', y, hne, hy', hy⟩
  exact heq ▸ hxy'

/-- At a regular value of `s`, the tiny-cell rectangle condition follows from
the actual full relation, compactness, and the supplied open neighborhood. -/
theorem exists_open_fiber_rectangle_of_not_mem_singularValues
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactSpace X] [CompactSpace Y] [T2Space Z]
    {r : X → Z} {s : Y → Z} (hr : Continuous r) (hs : Continuous s)
    {R N : Relation X Y} (hbase : ∀ p ∈ R, r p.1 = s p.2)
    (hleft : ∀ x, ∃ y, (x, y) ∈ R) (hN : IsOpen N) (hRN : R ⊆ N)
    {a : Z} (ha : a ∉ SingularValues s) :
    ∃ V : Set Z, IsOpen V ∧ a ∈ V ∧ (r ⁻¹' V) ×ˢ (s ⁻¹' V) ⊆ N := by
  exact exists_open_fiber_rectangle_neighborhood hr hs hN
    ((fiber_rectangle_subset_of_not_mem_singularValues hbase hleft ha).trans hRN)

end Poincare4D
