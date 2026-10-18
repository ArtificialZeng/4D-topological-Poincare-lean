import IndexTwoSourceReparametrization
import ClosedExtensionFamily

/-! A genuine one-handle addition to the same original embedding family.
Only the original raw local restriction is input. The source reparametrization
and its ambient identity extension are constructed; global injectivity comes
from precomposition of the original embedding, not from a seam assertion. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyFiniteGluing
open Set Topology Function
open EdwardsKirbyMultiHandle
open scoped ContinuousMap

set_option maxHeartbeats 1000000

variable {P X Y : Type*} [TopologicalSpace P]
  [TopologicalSpace X] [TopologicalSpace Y]

/-- Add one actual index-two handle correction. `e` records the original local
embedding in its actual standard neighborhood; it is not a homeomorphism,
image-constancy certificate or desired deformation. `hlocal` is its literal
chart restriction. `hfrontier` and `hprotected` are properties of the supplied
closed handle's actual geometric location. -/
theorem exists_indexTwo_handle_addition
    (h : C(P × X,Y)) (hinj : ∀p,Injective (fun x => h (p,x)))
    (j : Source2 → X) (hj : IsClosedEmbedding j)
    (hfrontier : ∀x,j x ∈ frontier (range j) → x ∈ sourceBoundary2)
    (μ : Space2 → Y) (e : C(P,originalIndexTwoNeighborhood))
    (hlocal : ∀p x,h (p,j x) = μ ((e p).val.val x))
    (D : Set X) (hprotected : ∀x,j x ∈ D → x ∈ sourceBoundary2) :
    ∃ R : P × unitInterval → X ≃ₜ X,
    ∃ G : C((P × unitInterval) × X,Y),
      Continuous (fun q : (P × unitInterval) × X => R q.1 q.2) ∧
      Continuous (fun q : (P × unitInterval) × X => (R q.1).symm q.2) ∧
      (∀p,R (p,0) = Homeomorph.refl X) ∧
      (∀p t x,R (p,t) (j x) = j (indexTwoSourceReparametrization (e p) t x)) ∧
      (∀p t x,x ∉ interior (range j) → R (p,t) x = x) ∧
      (∀p t x,x ∈ D → R (p,t) x = x) ∧
      (∀p t,Injective (fun x => G ((p,t),x))) ∧
      (∀p x,G ((p,0),x) = h (p,x)) ∧
      (∀p t x,x ∉ interior (range j) → G ((p,t),x) = h (p,x)) ∧
      (∀p t x,x ∈ D → G ((p,t),x) = h (p,x)) ∧
      (∀p t x,G ((p,t),j x) = μ ((originalIndexTwoDeformation (e p,t)).val x)) ∧
      (∀p x,‖x.2.val‖ ≤ 1 → G ((p,1),j x) = μ (inclusion2 x)) ∧
      (∀p,(e p).val = inclusionEmbedding2 →
        ∀t,R (p,t) = Homeomorph.refl X ∧ ∀x,G ((p,t),x) = h (p,x)) := by
  let r : P × unitInterval → Source2 ≃ₜ Source2 :=
    fun p => indexTwoSourceReparametrization (e p.1) p.2
  let toLocal : C((P × unitInterval) × Source2,
      originalIndexTwoNeighborhood × unitInterval × Source2) :=
    ⟨fun q => (e q.1.1,q.1.2,q.2),
      (e.continuous.comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)⟩
  have hr : Continuous (fun q : (P × unitInterval) × Source2 => r q.1 q.2) := by
    change Continuous (fun q : (P × unitInterval) × Source2 =>
      indexTwoSourceReparametrization (e q.1.1) q.1.2 q.2)
    have hc := Continuous.comp
      (g := fun q : originalIndexTwoNeighborhood × unitInterval × Source2 =>
        indexTwoSourceReparametrization q.1 q.2.1 q.2.2)
      (f := (toLocal : ((P × unitInterval) × Source2) → _))
      continuous_indexTwoSourceReparametrization toLocal.continuous
    exact hc
  have hrinv : Continuous (fun q : (P × unitInterval) × Source2 => (r q.1).symm q.2) := by
    change Continuous (fun q : (P × unitInterval) × Source2 =>
      (indexTwoSourceReparametrization (e q.1.1) q.1.2).symm q.2)
    have hc := Continuous.comp
      (g := fun q : originalIndexTwoNeighborhood × unitInterval × Source2 =>
        (indexTwoSourceReparametrization q.1 q.2.1).symm q.2.2)
      (f := (toLocal : ((P × unitInterval) × Source2) → _))
      continuous_indexTwoSourceReparametrization_symm toLocal.continuous
    exact hc
  have hrfix (p : P × unitInterval) (x : Source2)
      (hx : j x ∈ frontier (range j)) : r p x = x :=
    indexTwoSourceReparametrization_boundary (e p.1) p.2 x (hfrontier x hx)
  obtain ⟨R,hR,hRout,hRc,hRci,hRid⟩ :=
    exists_homeomorph_extension_family_of_isClosedEmbedding hj r hrfix hr hrinv
  let G : C((P × unitInterval) × X,Y) :=
    h.comp ⟨fun q => (q.1.1,R q.1 q.2),
      (continuous_fst.comp continuous_fst).prodMk hRc⟩
  have hD (p : P) (t : unitInterval) (x : X) (hx : x ∈ D) : R (p,t) x = x := by
    by_cases hmem : x ∈ range j
    · obtain ⟨y,rfl⟩ := hmem
      rw [hR]
      exact congrArg j (indexTwoSourceReparametrization_boundary (e p) t y (hprotected y hx))
    · exact hRout (p,t) x (fun hi => hmem (interior_subset hi))
  have hGlocal (p : P) (t : unitInterval) (x : Source2) :
      G ((p,t),j x) = μ ((originalIndexTwoDeformation (e p,t)).val x) := by
    change h (p,R (p,t) (j x)) = _
    rw [hR,hlocal,indexTwoSourceReparametrization_formula]
  refine ⟨R,G,hRc,hRci,?_,?_,?_,hD,?_,?_,?_,?_,hGlocal,?_,?_⟩
  · intro p
    apply hRid
    exact indexTwoSourceReparametrization_zero (e p)
  · exact fun p t x => hR (p,t) x
  · exact fun p t x hx => hRout (p,t) x hx
  · intro p t
    exact (hinj p).comp (R (p,t)).injective
  · intro p x
    change h (p,R (p,0) x) = _
    rw [hRid (p,0) (indexTwoSourceReparametrization_zero (e p))]
    rfl
  · intro p t x hx
    change h (p,R (p,t) x) = _
    rw [hRout (p,t) x hx]
  · intro p t x hx
    change h (p,R (p,t) x) = _
    rw [hD p t x hx]
  · intro p x hx
    rw [hGlocal,originalIndexTwoDeformation_one_central (e p) x hx]
  · intro p hp t
    have he : e p = ⟨inclusionEmbedding2,inclusion_mem_originalIndexTwoNeighborhood⟩ :=
      Subtype.ext hp
    have hi : R (p,t) = Homeomorph.refl X := by
      apply hRid
      change indexTwoSourceReparametrization (e p) t = _
      rw [he,indexTwoSourceReparametrization_inclusion]
    refine ⟨hi,?_⟩
    intro x
    change h (p,R (p,t) x) = _
    rw [hi]
    rfl

end EdwardsKirbyFiniteGluing
