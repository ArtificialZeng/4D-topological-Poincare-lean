import Submission.P4D.Port436
import Submission.P4D.EmbeddingCoordinates

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! One common output contract. Its existence will be proved by five actual
index adapters; it is not an assumption of the final original-map consumer. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyUniformHandle
open Set Topology Function
open scoped ContinuousMap

structure LocalDeformation (k : Index) where
  neighborhood : TopologicalSpace.Opens (Emb k)
  inclusion_mem : inclusionEmbedding k ∈ neighborhood
  map : C(neighborhood × unitInterval,Emb k)
  zero : ∀e,map (e,0) = e.val
  central : ∀e x,x ∈ core k → (map (e,1)).val x = inclusion k x
  boundary : ∀e t,EqOn (map (e,t)).val e.val.val (sourceBoundary k)
  inclusion : ∀t,map (⟨inclusionEmbedding k,inclusion_mem⟩,t) = inclusionEmbedding k

/-- Transport a concrete original local construction, including its actual
parameter neighborhood, through an actual embedding-space homeomorphism. -/
theorem localDeformation_of_native {A : Type*} [TopologicalSpace A] (k : Index)
    (E : A ≃ₜ Emb k) (a0 : A) (ha0 : E a0 = inclusionEmbedding k)
    (P : TopologicalSpace.Opens A) (hi : a0 ∈ P) (Ψ : C(P × unitInterval,A))
    (hzero : ∀e,Ψ (e,0) = e.val)
    (hcentral : ∀e x,x ∈ core k → (E (Ψ (e,1))).val x = inclusion k x)
    (hboundary : ∀e t,EqOn (E (Ψ (e,t))).val (E e.val).val (sourceBoundary k))
    (hinclusion : ∀t,Ψ (⟨a0,hi⟩,t) = a0) : Nonempty (LocalDeformation k) := by
  let P' : TopologicalSpace.Opens (Emb k) := ⟨E '' (P : Set A),E.isOpenMap _ P.isOpen⟩
  let eqv : P ≃ₜ P' := E.image P
  have hi' : inclusionEmbedding k ∈ P' := ⟨a0,hi,ha0⟩
  let F : C(P' × unitInterval,Emb k) :=
    ⟨fun q => E (Ψ (eqv.symm q.1,q.2)),E.continuous.comp
      (Ψ.continuous.comp ((eqv.symm.continuous.comp continuous_fst).prodMk continuous_snd))⟩
  have he (p : P') : E (eqv.symm p).val = p.val :=
    congrArg Subtype.val (eqv.apply_symm_apply p)
  have hinv : eqv.symm ⟨inclusionEmbedding k,hi'⟩ = ⟨a0,hi⟩ := by
    apply eqv.injective
    rw [eqv.apply_symm_apply]
    exact Subtype.ext ha0.symm
  refine ⟨⟨P',hi',F,?_,?_,?_,?_⟩⟩
  · intro e
    change E (Ψ (eqv.symm e,0)) = e.val
    rw [hzero,he]
  · intro e x hx
    exact hcentral (eqv.symm e) x hx
  · intro e t x hx
    have h := hboundary (eqv.symm e) t hx
    rw [he] at h
    exact h
  · intro t
    change E (Ψ (eqv.symm _,t)) = _
    rw [hinv,hinclusion,ha0]

/-- Every constructed local model has arbitrary full-time open-neighborhood
control, by compact time and its proved inclusion normalization. -/
theorem LocalDeformation.within {k : Index} (D : LocalDeformation k)
    (Q : TopologicalSpace.Opens (Emb k)) (hQ : inclusionEmbedding k ∈ Q) :
    ∃(P : TopologicalSpace.Opens (Emb k))(hi : inclusionEmbedding k ∈ P)
      (Ψ : C(P × unitInterval,Emb k)),
      (∀e,Ψ (e,0) = e.val) ∧
      (∀e x,x ∈ core k → (Ψ (e,1)).val x = EdwardsKirbyUniformHandle.inclusion k x) ∧
      (∀e t,EqOn (Ψ (e,t)).val e.val.val (sourceBoundary k)) ∧
      (∀t,Ψ (⟨inclusionEmbedding k,hi⟩,t) = inclusionEmbedding k) ∧
      (∀e t,Ψ (e,t) ∈ Q) := by
  let R : TopologicalSpace.Opens D.neighborhood :=
    ⟨{e | MapsTo (D.map.curry e) univ Q},
      (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ Q.isOpen).preimage D.map.curry.continuous⟩
  have hR : (⟨inclusionEmbedding k,D.inclusion_mem⟩ : D.neighborhood) ∈ R := by
    intro t _
    change D.map (_,t) ∈ Q
    rw [D.inclusion]
    exact hQ
  let P : TopologicalSpace.Opens (Emb k) :=
    ⟨Subtype.val '' (R : Set D.neighborhood),D.neighborhood.isOpenEmbedding'.isOpenMap _ R.isOpen⟩
  have hi : inclusionEmbedding k ∈ P := ⟨⟨inclusionEmbedding k,D.inclusion_mem⟩,hR,rfl⟩
  have hsub : (P : Set (Emb k)) ⊆ D.neighborhood := by
    rintro e ⟨p,_,rfl⟩
    exact p.property
  let base : C(P,D.neighborhood) := ⟨fun p => ⟨p.val,hsub p.property⟩,continuous_subtype_val.subtype_mk _⟩
  let Ψ : C(P × unitInterval,Emb k) :=
    D.map.comp ⟨fun q => (base q.1,q.2),(base.continuous.comp continuous_fst).prodMk continuous_snd⟩
  refine ⟨P,hi,Ψ,?_,?_,?_,?_,?_⟩
  · intro e
    exact D.zero (base e)
  · intro e x hx
    exact D.central (base e) x hx
  · intro e t
    exact D.boundary (base e) t
  · intro t
    have hb : base ⟨inclusionEmbedding k,hi⟩ = ⟨inclusionEmbedding k,D.inclusion_mem⟩ := rfl
    change D.map (base _,t) = _
    rw [hb,D.inclusion]
  · intro e t
    obtain ⟨p,hp,hpe⟩ := e.property
    have hb : base e = p := Subtype.ext hpe.symm
    change D.map (base e,t) ∈ Q
    rw [hb]
    exact hp (mem_univ t)

end EdwardsKirbyUniformHandle
