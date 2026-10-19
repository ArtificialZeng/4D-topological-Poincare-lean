import ClosedRegionPairPasting

/-! A nonvacuous family of inputs: every S and every closed K admit the
identity pair datum, and actual gluing returns the identity on S. No
nonemptiness or separation assumptions are needed. -/

open Set
open scoped Topology Classical

namespace Poincare4D.ClosedRegionPairPasting

variable {X : Type*} [TopologicalSpace X] {S K : Set X}

example (hK : IsClosed K) :
    closedRegionPairHomeomorph hK (Homeomorph.refl (S ∩ K : Set X))
      (fun _ _ => Iff.rfl) (fun _ _ => rfl) = Homeomorph.refl S := by
  apply Homeomorph.ext
  intro x
  apply Subtype.ext
  by_cases hx : (x : X) ∈ K
  · exact closedRegionPairHomeomorph_on_region hK (Homeomorph.refl _)
      (fun _ _ => Iff.rfl) (fun _ _ => rfl) x hx
  · exact regionMap_outside_region (Homeomorph.refl _) (fun _ _ => Iff.rfl) x hx

end Poincare4D.ClosedRegionPairPasting
