import Submission.P4D.Port436
import Submission.P4D.LashofHandleContract
import Mathlib.Topology.Homeomorph.Lemmas

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Topology Function
open scoped ContinuousMap

namespace CompactIsotopySource

variable {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X]
  [TopologicalSpace Y]

/-- The actual total parameter-preserving homeomorphism associated to a
family with both joint continuities. -/
def familyTotalHomeomorph (R : P → X ≃ₜ X)
    (hR : Continuous (fun q : P × X => R q.1 q.2))
    (hRi : Continuous (fun q : P × X => (R q.1).symm q.2)) :
    (P × X) ≃ₜ (P × X) where
  toFun q := (q.1,R q.1 q.2)
  invFun q := (q.1,(R q.1).symm q.2)
  left_inv q := Prod.ext rfl ((R q.1).symm_apply_apply q.2)
  right_inv q := Prod.ext rfl ((R q.1).apply_symm_apply q.2)
  continuous_toFun := continuous_fst.prodMk hR
  continuous_invFun := continuous_fst.prodMk hRi

/-- Equal fibre images of two actual total embeddings give source
homeomorphisms, including genuine joint continuity of their inverses. -/
theorem exists_source_homeomorph_family
    (f g : C(P × X,Y))
    (hf : IsEmbedding (fun q : P × X => (q.1, f q)))
    (hg : IsEmbedding (fun q : P × X => (q.1, g q)))
    (hrange : ∀ p, range (fun x => g (p,x)) = range (fun x => f (p,x))) :
    ∃ R : P → X ≃ₜ X,
      Continuous (fun q : P × X => R q.1 q.2) ∧
      Continuous (fun q : P × X => (R q.1).symm q.2) ∧
      (∀ p x, f (p,R p x) = g (p,x)) ∧
      (∀ p x, g (p,x) = f (p,x) → R p x = x) ∧
      (∀ p, (∀ x, g (p,x) = f (p,x)) → R p = Homeomorph.refl X) := by
  have hr : range (fun q : P × X => (q.1, g q)) =
      range (fun q : P × X => (q.1, f q)) := by
    ext y
    constructor
    · rintro ⟨⟨p,x⟩, rfl⟩
      obtain ⟨z, hz⟩ := (hrange p).subset ⟨x,rfl⟩
      exact ⟨(p,z), Prod.ext rfl hz⟩
    · rintro ⟨⟨p,x⟩, rfl⟩
      obtain ⟨z, hz⟩ := (hrange p).symm.subset ⟨x,rfl⟩
      exact ⟨(p,z), Prod.ext rfl hz⟩
  let H : (P × X) ≃ₜ (P × X) :=
    hg.toHomeomorph.trans ((Homeomorph.setCongr hr).trans hf.toHomeomorph.symm)
  have he (q : P × X) : ( (H q).1, f (H q)) = (q.1, g q) := by
    have h := hf.toHomeomorph.apply_symm_apply
      ((Homeomorph.setCongr hr) (hg.toHomeomorph q))
    exact congrArg Subtype.val h
  have hfst (q : P × X) : (H q).1 = q.1 := congrArg (fun z : P × Y => z.1) (he q)
  have hifst (q : P × X) : (H.symm q).1 = q.1 := by
    have h := hfst (H.symm q)
    rw [H.apply_symm_apply] at h
    exact h.symm
  have hpair (p : P) (x : X) : H (p,x) = (p,(H (p,x)).2) :=
    Prod.ext (hfst (p,x)) rfl
  have hipair (p : P) (x : X) : H.symm (p,x) = (p,(H.symm (p,x)).2) :=
    Prod.ext (hifst (p,x)) rfl
  let R : P → X ≃ₜ X := fun p =>
    { toFun := fun x => (H (p,x)).2
      invFun := fun x => (H.symm (p,x)).2
      left_inv := by
        intro x
        have h := H.symm_apply_apply (p,x)
        rw [hpair] at h
        exact congrArg Prod.snd h
      right_inv := by
        intro x
        have h := H.apply_symm_apply (p,x)
        rw [hipair] at h
        exact congrArg Prod.snd h
      continuous_toFun := (H.continuous.comp (continuous_const.prodMk continuous_id)).snd
      continuous_invFun := (H.symm.continuous.comp (continuous_const.prodMk continuous_id)).snd }
  have hformula (p : P) (x : X) : f (p,R p x) = g (p,x) := by
    have h := congrArg Prod.snd (he (p,x))
    rw [hpair] at h
    exact h
  have hfix (p : P) (x : X) (hx : g (p,x) = f (p,x)) : R p x = x := by
    have hp : (p, f (p,R p x)) = (p, f (p,x)) :=
      Prod.ext rfl ((hformula p x).trans hx)
    have h : (p,R p x) = (p,x) := hf.injective hp
    exact congrArg Prod.snd h
  refine ⟨R, H.continuous.snd, H.symm.continuous.snd, hformula, hfix, ?_⟩
  intro p hp
  apply Homeomorph.ext
  exact fun x => hfix p x (hp x)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The total embedding hypothesis is produced on open Euclidean domains;
the parameter space remains arbitrary. -/
theorem isOpenEmbedding_total (U : TopologicalSpace.Opens E)
    (f : C(P × U,E)) (hi : ∀ p, Injective (fun x : U => f (p,x))) :
    IsOpenEmbedding (fun q : P × U => (q.1, f q)) := by
  have hreg := (LashofHandleContract.RegularFamily.ofInjectiveEuclidean U f hi).regular
  apply hreg.isOpenEmbedding_of_injective
  rintro ⟨p,x⟩ ⟨q,y⟩ he
  have hp : p = q := congrArg (fun z : P × E => z.1) he
  subst q
  exact Prod.ext rfl (hi p (congrArg (fun z : P × E => z.2) he))

theorem exists_euclidean_source_homeomorph_family
    (U : TopologicalSpace.Opens E) (f g : C(P × U,E))
    (hf : ∀ p, Injective (fun x : U => f (p,x)))
    (hg : ∀ p, Injective (fun x : U => g (p,x)))
    (hrange : ∀ p, range (fun x => g (p,x)) = range (fun x => f (p,x))) :
    ∃ R : P → U ≃ₜ U,
      Continuous (fun q : P × U => R q.1 q.2) ∧
      Continuous (fun q : P × U => (R q.1).symm q.2) ∧
      (∀ p x, f (p,R p x) = g (p,x)) ∧
      (∀ p x, g (p,x) = f (p,x) → R p x = x) ∧
      (∀ p, (∀ x, g (p,x) = f (p,x)) → R p = Homeomorph.refl U) :=
  exists_source_homeomorph_family f g
    (isOpenEmbedding_total U f hf).isEmbedding
    (isOpenEmbedding_total U g hg).isEmbedding hrange

/-- The inverse source change agrees with the original embedding on one
common open neighborhood of a compact set, after shrinking the parameter
neighborhood. The direction of the inverse is explicit. -/
theorem exists_inverse_agreement_neighborhood
    (U V : TopologicalSpace.Opens X) (C : Set U) (hC : IsCompact C)
    (hCV : ∀ x ∈ C, x.val ∈ V) (p₀ : P)
    (f g : C(P × U,X)) (hf : ∀ p, Injective (fun x : U => f (p,x)))
    (hbase : ∀ x : U, f (p₀,x) = x.val)
    (hfixed : ∀ p (x : U), x.val ∈ V → g (p,x) = x.val)
    (R : P → U ≃ₜ U) (hformula : ∀ p x, f (p,R p x) = g (p,x)) :
    ∃ P₀ : TopologicalSpace.Opens P, p₀ ∈ P₀ ∧
      ∃ N : TopologicalSpace.Opens U, C ⊆ N ∧
        ∀ p ∈ P₀, ∀ x ∈ N, ((R p).symm x).val = f (p,x) := by
  have hstart : ({p₀} : Set P) ×ˢ C ⊆ f ⁻¹' ((U : Set X) ∩ V) := by
    rintro ⟨p,x⟩ ⟨hp,hx⟩
    have hp' : p = p₀ := hp
    subst p
    change f (p₀,x) ∈ (U : Set X) ∩ V
    rw [hbase]
    exact ⟨x.property, hCV x hx⟩
  obtain ⟨P₀,N,hP,hN,hp,hCN,hprod⟩ :=
    generalized_tube_lemma isCompact_singleton hC
      ((U.isOpen.inter V.isOpen).preimage f.continuous) hstart
  refine ⟨⟨P₀,hP⟩, hp (mem_singleton p₀), ⟨N,hN⟩, hCN, ?_⟩
  intro p hp x hx
  have hy := hprod (show (p,x) ∈ P₀ ×ˢ N from ⟨hp,hx⟩)
  let y : U := ⟨f (p,x),hy.1⟩
  have hRy : R p y = x :=
    hf p ((hformula p y).trans (hfixed p y hy.2))
  have h := congrArg (R p).symm hRy
  rw [(R p).symm_apply_apply] at h
  exact congrArg Subtype.val h.symm

end CompactIsotopySource
