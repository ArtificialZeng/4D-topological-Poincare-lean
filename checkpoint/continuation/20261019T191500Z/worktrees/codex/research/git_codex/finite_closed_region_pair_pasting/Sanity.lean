import FiniteClosedRegionPairPasting

/-! A nonvacuous family of finite-patching inputs: for EVERY finite disjoint
closed family and EVERY S, the identity local pair family satisfies the input
contract and the constructed homeomorphism is exactly identity on S. This
also covers the empty finite index type without a hidden Nonempty premise. -/

open Set
open scoped Topology Classical

namespace Poincare4D.FiniteClosedRegionPairPasting

variable {X ι : Type*} [TopologicalSpace X] [Fintype ι]
  {S : Set X} {K : ι → Set X}

example (hK : ∀ i, IsClosed (K i))
    (hd : Pairwise (fun i j => Disjoint (K i) (K j))) :
    finiteClosedRegionPairHomeomorph hK hd
      (fun i => Homeomorph.refl (S ∩ K i : Set X))
      (fun _ _ => Iff.rfl) (fun _ _ _ => rfl) = Homeomorph.refl S := by
  apply Homeomorph.ext
  intro x
  apply Subtype.ext
  by_cases hx : ∃ i, (x : X) ∈ K i
  · obtain ⟨i, hi⟩ := hx
    exact finiteClosedRegionPairHomeomorph_on_region hK hd
      (fun i => Homeomorph.refl (S ∩ K i : Set X))
      (fun _ _ => Iff.rfl) (fun _ _ _ => rfl) i x hi
  · exact finiteRegionMap_outside_regions (fun i => Homeomorph.refl _)
      (fun _ _ => Iff.rfl) x (by simpa only [not_exists] using hx)

end Poincare4D.FiniteClosedRegionPairPasting
