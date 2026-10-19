import Poincare4D.FlatCellBasis

/-!
Flat cell neighborhood operations using actual ambient homeomorphisms and
mutually separated unions. Mere disjointness is not used as a substitute for
separation from the other set's closure.
-/

namespace Poincare4D

open Set Metric _root_.Topology

/-- Compose each full Euclidean chart with the actual ambient homeomorphism. -/
theorem HasFlatCellNeighborhoods.image
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} (hA : HasFlatCellNeighborhoods A) (e : X ≃ₜ Y) :
    HasFlatCellNeighborhoods (e '' A) := by
  intro p hp U hU hpU
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨φ, hφ, haφ, hφU, hboundary⟩ :=
    hA a ha (e ⁻¹' U) (hU.preimage e.continuous) hpU
  refine ⟨e ∘ φ, e.isOpenEmbedding.comp hφ, ?_, ?_, ?_⟩
  · obtain ⟨v, hv, hva⟩ := haφ
    exact ⟨v, hv, congrArg e hva⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact hφU ⟨v, hv, rfl⟩
  · apply disjoint_left.mpr
    rintro y ⟨x, hx, hxy⟩ ⟨v, hv, hvy⟩
    exact disjoint_left.mp hboundary hx ⟨v, hv, e.injective (hvy.trans hxy.symm)⟩

/-- Preimages by an actual ambient homeomorphism preserve flat neighborhoods. -/
theorem HasFlatCellNeighborhoods.preimage
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set Y} (hA : HasFlatCellNeighborhoods A) (e : X ≃ₜ Y) :
    HasFlatCellNeighborhoods (e ⁻¹' A) := by
  have heq : e.symm '' A = e ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [mem_preimage, e.apply_symm_apply] using hy
    · intro hx
      exact ⟨e x, hx, e.symm_apply_apply x⟩
  rw [← heq]
  exact hA.image e.symm

/-- Flat neighborhoods are invariant under an actual ambient homeomorphism. -/
theorem hasFlatCellNeighborhoods_image_iff
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (e : X ≃ₜ Y) :
    HasFlatCellNeighborhoods (e '' A) ↔ HasFlatCellNeighborhoods A := by
  constructor
  · intro h
    have heq : e ⁻¹' (e '' A) = A := preimage_image_eq _ e.injective
    simpa only [heq] using h.preimage e
  · exact fun h => h.image e

/-- Both closure-disjointness conditions are needed: each point admits a chart
whose whole closed cell misses the other obstacle. The two chart boundaries
therefore miss the entire union. -/
theorem HasFlatCellNeighborhoods.union_of_mutually_separated
    {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : HasFlatCellNeighborhoods A) (hB : HasFlatCellNeighborhoods B)
    (hAB : Disjoint (closure A) B) (hBA : Disjoint A (closure B)) :
    HasFlatCellNeighborhoods (A ∪ B) := by
  intro p hp U hU hpU
  rcases hp with hpA | hpB
  · have hpnotB : p ∉ closure B := fun hpB => disjoint_left.mp hBA hpA hpB
    obtain ⟨φ, hφ, hpφ, hφU, hboundaryA⟩ :=
      hA p hpA (U ∩ (closure B)ᶜ) (hU.inter isClosed_closure.isOpen_compl)
        ⟨hpU, hpnotB⟩
    refine ⟨φ, hφ, hpφ, fun x hx => (hφU hx).1, ?_⟩
    apply disjoint_union_left.mpr
    refine ⟨hboundaryA, disjoint_left.mpr ?_⟩
    rintro x hxB ⟨v, hv, rfl⟩
    exact (hφU ⟨v, sphere_subset_closedBall hv, rfl⟩).2 (subset_closure hxB)
  · have hpnotA : p ∉ closure A := fun hpA => disjoint_left.mp hAB hpA hpB
    obtain ⟨φ, hφ, hpφ, hφU, hboundaryB⟩ :=
      hB p hpB (U ∩ (closure A)ᶜ) (hU.inter isClosed_closure.isOpen_compl)
        ⟨hpU, hpnotA⟩
    refine ⟨φ, hφ, hpφ, fun x hx => (hφU hx).1, ?_⟩
    apply disjoint_union_left.mpr
    refine ⟨disjoint_left.mpr ?_, hboundaryB⟩
    rintro x hxA ⟨v, hv, rfl⟩
    exact (hφU ⟨v, sphere_subset_closedBall hv, rfl⟩).2 (subset_closure hxA)

end Poincare4D
