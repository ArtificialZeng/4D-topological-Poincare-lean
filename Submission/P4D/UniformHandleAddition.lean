import Submission.P4D.Port436
import Submission.P4D.UniformSourceReparametrization
import Submission.P4D.ClosedExtensionFamily

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual source reparametrization and identity extension for all five
constructed local models. This consumes the five concrete adapters; the
caller supplies only the original local restriction and its geometric chart. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyUniformHandle
open Set Topology Function
open scoped ContinuousMap
variable {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]

/-- Add one of the five actual local corrections to the same original
embedding by precomposition with the constructed ambient homeomorphism. -/
theorem exists_uniform_handle_addition (k : Index)
    (h : C(P × X,Y)) (hinj : ∀p,Injective (fun x => h (p,x)))
    (j : Source k → X) (hj : IsClosedEmbedding j)
    (hfrontier : ∀x,j x ∈ frontier (range j) → x ∈ sourceBoundary k)
    (μ : Target k → Y) (e : C(P,(actualLocalData k).neighborhood))
    (hlocal : ∀p x,h (p,j x) = μ ((e p).val.val x))
    (D : Set X) (hprotected : ∀x,j x ∈ D → x ∈ sourceBoundary k) :
    ∃ R : P × unitInterval → X ≃ₜ X,
    ∃ G : C((P × unitInterval) × X,Y),
      Continuous (fun q : (P × unitInterval) × X => R q.1 q.2) ∧
      Continuous (fun q : (P × unitInterval) × X => (R q.1).symm q.2) ∧
      (∀p,R (p,0) = Homeomorph.refl X) ∧
      (∀p t x,R (p,t) (j x) = j (sourceReparametrization k (e p) t x)) ∧
      (∀p t x,x ∉ interior (range j) → R (p,t) x = x) ∧
      (∀p t x,x ∈ D → R (p,t) x = x) ∧
      (∀p t,Injective (fun x => G ((p,t),x))) ∧
      (∀p x,G ((p,0),x) = h (p,x)) ∧
      (∀p t x,x ∉ interior (range j) → G ((p,t),x) = h (p,x)) ∧
      (∀p t x,x ∈ D → G ((p,t),x) = h (p,x)) ∧
      (∀p t x,G ((p,t),j x) = μ (((actualLocalData k).map (e p,t)).val x)) ∧
      (∀p x,x ∈ core k → G ((p,1),j x) = μ (inclusion k x)) ∧
      (∀p,(e p).val = inclusionEmbedding k →
        ∀t,R (p,t) = Homeomorph.refl X ∧ ∀x,G ((p,t),x) = h (p,x)) := by
  let r : P × unitInterval → Source k ≃ₜ Source k :=
    fun p => sourceReparametrization k (e p.1) p.2
  let toLocal : C((P × unitInterval) × Source k,
      (actualLocalData k).neighborhood × unitInterval × Source k) :=
    ⟨fun q => (e q.1.1,q.1.2,q.2),
      (e.continuous.comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)⟩
  have hr : Continuous (fun q : (P × unitInterval) × Source k => r q.1 q.2) :=
    Continuous.comp (g := fun q : (actualLocalData k).neighborhood × unitInterval × Source k =>
      sourceReparametrization k q.1 q.2.1 q.2.2)
      (f := (toLocal : ((P × unitInterval) × Source k) → _))
      (continuous_sourceReparametrization k) toLocal.continuous
  have hrinv : Continuous (fun q : (P × unitInterval) × Source k => (r q.1).symm q.2) :=
    Continuous.comp (g := fun q : (actualLocalData k).neighborhood × unitInterval × Source k =>
      (sourceReparametrization k q.1 q.2.1).symm q.2.2)
      (f := (toLocal : ((P × unitInterval) × Source k) → _))
      (continuous_sourceReparametrization_symm k) toLocal.continuous
  have hrfix (p : P × unitInterval) (x : Source k)
      (hx : j x ∈ frontier (range j)) : r p x = x :=
    sourceReparametrization_boundary k (e p.1) p.2 x (hfrontier x hx)
  obtain ⟨R,hR,hRout,hRc,hRci,hRid⟩ :=
    EdwardsKirbyFiniteGluing.exists_homeomorph_extension_family_of_isClosedEmbedding
      hj r hrfix hr hrinv
  let G : C((P × unitInterval) × X,Y) :=
    h.comp ⟨fun q => (q.1.1,R q.1 q.2),
      (continuous_fst.comp continuous_fst).prodMk hRc⟩
  have hD (p : P) (t : unitInterval) (x : X) (hx : x ∈ D) : R (p,t) x = x := by
    by_cases hmem : x ∈ range j
    · obtain ⟨y,rfl⟩ := hmem
      rw [hR]
      exact congrArg j (sourceReparametrization_boundary k (e p) t y (hprotected y hx))
    · exact hRout (p,t) x (fun hi => hmem (interior_subset hi))
  have hGlocal (p : P) (t : unitInterval) (x : Source k) :
      G ((p,t),j x) = μ (((actualLocalData k).map (e p,t)).val x) := by
    change h (p,R (p,t) (j x)) = _
    rw [hR,hlocal,sourceReparametrization_formula]
  refine ⟨R,G,hRc,hRci,?_,?_,?_,hD,?_,?_,?_,?_,hGlocal,?_,?_⟩
  · intro p
    apply hRid
    exact sourceReparametrization_zero k (e p)
  · exact fun p t x => hR (p,t) x
  · exact fun p t x hx => hRout (p,t) x hx
  · intro p t
    exact (hinj p).comp (R (p,t)).injective
  · intro p x
    change h (p,R (p,0) x) = _
    rw [hRid (p,0) (sourceReparametrization_zero k (e p))]
    rfl
  · intro p t x hx
    change h (p,R (p,t) x) = _
    rw [hRout (p,t) x hx]
  · intro p t x hx
    change h (p,R (p,t) x) = _
    rw [hD p t x hx]
  · intro p x hx
    rw [hGlocal,(actualLocalData k).central (e p) x hx]
  · intro p hp t
    have he : e p = ⟨inclusionEmbedding k,(actualLocalData k).inclusion_mem⟩ := Subtype.ext hp
    have hi : R (p,t) = Homeomorph.refl X := by
      apply hRid
      change sourceReparametrization k (e p) t = _
      rw [he,sourceReparametrization_inclusion]
    refine ⟨hi,?_⟩
    intro x
    change h (p,R (p,t) x) = _
    rw [hi]
    rfl

end EdwardsKirbyUniformHandle
