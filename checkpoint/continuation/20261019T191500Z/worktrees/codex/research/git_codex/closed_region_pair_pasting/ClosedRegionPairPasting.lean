import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.ContinuousOn

/-! A homeomorphism on closed-region pairs, fixed on the seam, extends by
the identity to a homeomorphism of the whole pair. Only the region is closed;
neither subset must be closed and the ambient space need not be Hausdorff. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped Topology Classical

namespace Poincare4D.ClosedRegionPairPasting

variable {X : Type*} [TopologicalSpace X] {S T K : Set X}

/-- The actual pair map, using h inside K and the literal ambient identity
outside K. Its range belongs to T by the original outside agreement. -/
def regionMap (h : (S ∩ K : Set X) ≃ₜ (T ∩ K : Set X))
    (houtside : ∀ x : X, x ∉ interior K → (x ∈ S ↔ x ∈ T)) (x : S) : T :=
  if hx : (x : X) ∈ K then
    ⟨(h ⟨x, x.property, hx⟩ : X), (h ⟨x, x.property, hx⟩).property.1⟩
  else
    ⟨x, (houtside x (fun hi => hx (interior_subset hi))).mp x.property⟩

theorem regionMap_on_region (h : (S ∩ K : Set X) ≃ₜ (T ∩ K : Set X))
    (houtside : ∀ x : X, x ∉ interior K → (x ∈ S ↔ x ∈ T))
    (x : S) (hx : (x : X) ∈ K) :
    (regionMap h houtside x : X) = (h ⟨x, x.property, hx⟩ : X) := by
  simp only [regionMap, dite_eq_left hx]

theorem regionMap_outside_region (h : (S ∩ K : Set X) ≃ₜ (T ∩ K : Set X))
    (houtside : ∀ x : X, x ∉ interior K → (x ∈ S ↔ x ∈ T))
    (x : S) (hx : (x : X) ∉ K) : (regionMap h houtside x : X) = x := by
  simp only [regionMap, dite_eq_right hx]

/-- The seam agreement extends the identity formula to the whole complement
of interior K, including points lying in the closed region itself. -/
theorem regionMap_outside_interior (h : (S ∩ K : Set X) ≃ₜ (T ∩ K : Set X))
    (houtside : ∀ x : X, x ∉ interior K → (x ∈ S ↔ x ∈ T))
    (hfix : ∀ x : (S ∩ K : Set X), (x : X) ∉ interior K → (h x : X) = x)
    (x : S) (hx : (x : X) ∉ interior K) : (regionMap h houtside x : X) = x := by
  by_cases hk : (x : X) ∈ K
  · rw [regionMap_on_region h houtside x hk]
    exact hfix ⟨x, x.property, hk⟩ hx
  · exact regionMap_outside_region h houtside x hk

/-- The inverse seam condition is proved, rather than added as a premise. -/
theorem symm_fixes_seam (h : (S ∩ K : Set X) ≃ₜ (T ∩ K : Set X))
    (houtside : ∀ x : X, x ∉ interior K → (x ∈ S ↔ x ∈ T))
    (hfix : ∀ x : (S ∩ K : Set X), (x : X) ∉ interior K → (h x : X) = x) :
    ∀ x : (T ∩ K : Set X), (x : X) ∉ interior K → (h.symm x : X) = x := by
  intro x hx
  let z : (S ∩ K : Set X) := ⟨x, (houtside x hx).mpr x.property.1, x.property.2⟩
  have hz : h z = x := Subtype.ext (hfix z hx)
  simpa only [Homeomorph.symm_apply_apply] using
    congrArg (fun y : (T ∩ K : Set X) => (h.symm y : X)) hz.symm

theorem regionMap_leftInverse (h : (S ∩ K : Set X) ≃ₜ (T ∩ K : Set X))
    (houtside : ∀ x : X, x ∉ interior K → (x ∈ S ↔ x ∈ T)) :
    Function.LeftInverse (regionMap h.symm (fun x hx => (houtside x hx).symm))
      (regionMap h houtside) := by
  intro x
  apply Subtype.ext
  by_cases hx : (x : X) ∈ K
  · let z : (S ∩ K : Set X) := ⟨x, x.property, hx⟩
    have heq : (regionMap h houtside x : X) = (h z : X) :=
      regionMap_on_region h houtside x hx
    have hm : (regionMap h houtside x : X) ∈ K := by
      rw [heq]
      exact (h z).property.2
    rw [regionMap_on_region h.symm _ _ hm]
    have hz : (⟨(regionMap h houtside x : X), (regionMap h houtside x).property,
        hm⟩ : (T ∩ K : Set X)) = h z := Subtype.ext heq
    rw [hz, h.symm_apply_apply]
  · have hm : (regionMap h houtside x : X) ∉ K := by
      rw [regionMap_outside_region h houtside x hx]
      exact hx
    rw [regionMap_outside_region h.symm _ _ hm, regionMap_outside_region h houtside x hx]

/-- Finite closed-set pasting on the ORIGINAL source subtype, using the
preimages of K and of the complement of interior K. No global ambient
homeomorphism or separation axiom is assumed. -/
theorem continuous_regionMap (hK : IsClosed K) (h : (S ∩ K : Set X) ≃ₜ (T ∩ K : Set X))
    (houtside : ∀ x : X, x ∉ interior K → (x ∈ S ↔ x ∈ T))
    (hfix : ∀ x : (S ∩ K : Set X), (x : X) ∉ interior K → (h x : X) = x) :
    Continuous (regionMap h houtside) := by
  let A : Set S := {x | (x : X) ∈ K}
  let B : Set S := {x | (x : X) ∉ interior K}
  have hA : IsClosed A := hK.preimage continuous_subtype_val
  have hB : IsClosed B := isOpen_interior.isClosed_compl.preimage continuous_subtype_val
  have hi : ContinuousOn (regionMap h houtside) A := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let lift : A → (S ∩ K : Set X) := fun x => ⟨(x.val : X), x.val.property, x.property⟩
    have hlift : Continuous lift :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hc : Continuous (fun x : A =>
        (⟨(h (lift x) : X), (h (lift x)).property.1⟩ : T)) :=
      ((h.continuous_toFun.comp hlift).subtype_val).subtype_mk _
    exact hc.congr (fun x => Subtype.ext
      (regionMap_on_region h houtside x.val x.property).symm)
  have ho : ContinuousOn (regionMap h houtside) B := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc : Continuous (fun x : B =>
        (⟨(x.val : X), (houtside x.val x.property).mp x.val.property⟩ : T)) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact hc.congr (fun x => Subtype.ext
      (regionMap_outside_interior h houtside hfix x.val x.property).symm)
  have hcover : A ∪ B = univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    by_cases hx : (x : X) ∈ K
    · exact Or.inl hx
    · exact Or.inr (fun hi => hx (interior_subset hi))
  simpa only [hcover, continuousOn_univ] using hi.union_of_isClosed ho hA hB

/-- Closed-region pair gluing, in a completely general ambient topological
space. Both inverse identities and continuity are proved from the local pair
homeomorphism and its seam agreement. -/
def closedRegionPairHomeomorph (hK : IsClosed K) (h : (S ∩ K : Set X) ≃ₜ (T ∩ K : Set X))
    (houtside : ∀ x : X, x ∉ interior K → (x ∈ S ↔ x ∈ T))
    (hfix : ∀ x : (S ∩ K : Set X), (x : X) ∉ interior K → (h x : X) = x) : S ≃ₜ T where
  toFun := regionMap h houtside
  invFun := regionMap h.symm (fun x hx => (houtside x hx).symm)
  left_inv := regionMap_leftInverse h houtside
  right_inv := regionMap_leftInverse h.symm (fun x hx => (houtside x hx).symm)
  continuous_toFun := continuous_regionMap hK h houtside hfix
  continuous_invFun := continuous_regionMap hK h.symm
    (fun x hx => (houtside x hx).symm) (symm_fixes_seam h houtside hfix)

theorem closedRegionPairHomeomorph_on_region (hK : IsClosed K)
    (h : (S ∩ K : Set X) ≃ₜ (T ∩ K : Set X))
    (houtside : ∀ x : X, x ∉ interior K → (x ∈ S ↔ x ∈ T))
    (hfix : ∀ x : (S ∩ K : Set X), (x : X) ∉ interior K → (h x : X) = x)
    (x : S) (hx : (x : X) ∈ K) :
    (closedRegionPairHomeomorph hK h houtside hfix x : X) =
      (h ⟨x, x.property, hx⟩ : X) :=
  regionMap_on_region h houtside x hx

theorem closedRegionPairHomeomorph_outside_interior (hK : IsClosed K)
    (h : (S ∩ K : Set X) ≃ₜ (T ∩ K : Set X))
    (houtside : ∀ x : X, x ∉ interior K → (x ∈ S ↔ x ∈ T))
    (hfix : ∀ x : (S ∩ K : Set X), (x : X) ∉ interior K → (h x : X) = x)
    (x : S) (hx : (x : X) ∉ interior K) :
    (closedRegionPairHomeomorph hK h houtside hfix x : X) = x :=
  regionMap_outside_interior h houtside hfix x hx

end Poincare4D.ClosedRegionPairPasting

#print axioms Poincare4D.ClosedRegionPairPasting.closedRegionPairHomeomorph
