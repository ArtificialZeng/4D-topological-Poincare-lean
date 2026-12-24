module

public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Sets.Opens

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-!
# Identity extension from an open subset

A homeomorphism family on an open subset, fixed off a closed ambient carrier
contained in that subset, extends by the literal identity to an ambient
homeomorphism family. Both parameter-dependent maps are continuous. No
separation or compactness assumptions are used.
-/

@[expose] public section

open Set TopologicalSpace

namespace OpenSubsetHomeomorph

variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]

/-- The literal map on `U`, extended by identity on its complement. -/
noncomputable def extendMap (U : Opens X) (f : U → U) (x : X) : X := by
  classical
  exact if hx : x ∈ U then (f ⟨x, hx⟩).val else x

private theorem extendMap_of_mem (U : Opens X) (f : U → U) {x : X} (hx : x ∈ U) :
    extendMap U f x = (f ⟨x, hx⟩).val := by
  classical
  simp [extendMap, hx]

private theorem extendMap_of_not_mem (U : Opens X) (f : U → U) {x : X} (hx : x ∉ U) :
    extendMap U f x = x := by
  classical
  simp [extendMap, hx]

private theorem extendMap_fix (U : Opens X) {K : Set X} (f : U → U)
    (hfix : ∀ x : U, x.val ∉ K → f x = x) {x : X} (hx : x ∉ K) :
    extendMap U f x = x := by
  by_cases hU : x ∈ U
  · rw [extendMap_of_mem U f hU, hfix ⟨x, hU⟩ hx]
  · exact extendMap_of_not_mem U f hU

private theorem continuous_extendMap (U : Opens X) {K : Set X}
    (hK : IsClosed K) (hKU : K ⊆ U) (f : P → U → U)
    (hf : Continuous (fun z : P × U => f z.1 z.2))
    (hfix : ∀ p (x : U), x.val ∉ K → f p x = x) :
    Continuous (fun z : P × X => extendMap U (f z.1) z.2) := by
  have hOnU : ContinuousOn (fun z : P × X => extendMap U (f z.1) z.2)
      (Prod.snd ⁻¹' (U : Set X)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let a : {z : P × X // z.2 ∈ U} → P × U :=
      fun z => (z.val.1, ⟨z.val.2, z.property⟩)
    have ha : Continuous a :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk fun z => z.property)
    apply (continuous_subtype_val.comp (hf.comp ha)).congr
    intro z
    exact (extendMap_of_mem U (f z.val.1) z.property).symm
  have hOnK : ContinuousOn (fun z : P × X => extendMap U (f z.1) z.2)
      (Prod.snd ⁻¹' Kᶜ) := by
    apply continuous_snd.continuousOn.congr
    intro z hz
    exact extendMap_fix U (f z.1) (hfix z.1) hz
  have hcover : (Prod.snd ⁻¹' (U : Set X) : Set (P × X)) ∪ (Prod.snd ⁻¹' Kᶜ) = univ := by
    apply Set.eq_univ_of_forall
    intro z
    by_cases hz : z.2 ∈ K
    · exact Or.inl (hKU hz)
    · exact Or.inr hz
  rw [← continuousOn_univ, ← hcover]
  exact hOnU.union_of_isOpen hOnK
    (U.isOpen.preimage continuous_snd) (hK.isOpen_compl.preimage continuous_snd)

private theorem symm_fix (U : Opens X) {K : Set X} (r : U ≃ₜ U)
    (hfix : ∀ x : U, x.val ∉ K → r x = x) (x : U) (hx : x.val ∉ K) :
    r.symm x = x := by
  apply r.injective
  rw [r.apply_symm_apply, hfix x hx]

private theorem extendMap_left_inv (U : Opens X) (r : U ≃ₜ U) (x : X) :
    extendMap U r.symm (extendMap U r x) = x := by
  by_cases hx : x ∈ U
  · rw [extendMap_of_mem U r hx,
      extendMap_of_mem U r.symm (r ⟨x, hx⟩).property]
    exact congrArg Subtype.val (r.symm_apply_apply ⟨x, hx⟩)
  · rw [extendMap_of_not_mem U r hx, extendMap_of_not_mem U r.symm hx]

/-- The actual ambient homeomorphism obtained by using `R p` on the whole open
subset `U` and the identity outside `U`. The closed carrier is used only for
continuity at the ambient seam. -/
noncomputable def identityExtension (U : Opens X) {K : Set X}
    (hK : IsClosed K) (hKU : K ⊆ U) (R : P → U ≃ₜ U)
    (hR : Continuous (fun z : P × U => R z.1 z.2))
    (hRinv : Continuous (fun z : P × U => (R z.1).symm z.2))
    (hfix : ∀ p (x : U), x.val ∉ K → R p x = x) (p : P) : X ≃ₜ X where
  toFun := extendMap U (R p)
  invFun := extendMap U (R p).symm
  left_inv := by exact extendMap_left_inv U (R p)
  right_inv := by exact extendMap_left_inv U (R p).symm
  continuous_toFun := by
    exact (continuous_extendMap U hK hKU (fun q => R q) hR hfix).comp
      (continuous_const.prodMk continuous_id)
  continuous_invFun := by
    exact (continuous_extendMap U hK hKU (fun q => (R q).symm) hRinv
      (fun q => symm_fix U (R q) (hfix q))).comp
        (continuous_const.prodMk continuous_id)

/-- Joint continuity of the actual extended forward family. -/
theorem continuous_identityExtension (U : Opens X) {K : Set X}
    (hK : IsClosed K) (hKU : K ⊆ U) (R : P → U ≃ₜ U)
    (hR : Continuous (fun z : P × U => R z.1 z.2))
    (hRinv : Continuous (fun z : P × U => (R z.1).symm z.2))
    (hfix : ∀ p (x : U), x.val ∉ K → R p x = x) :
    Continuous (fun z : P × X => identityExtension U hK hKU R hR hRinv hfix z.1 z.2) :=
  continuous_extendMap U hK hKU (fun q => R q) hR hfix

/-- Joint continuity of the actual extended inverse family. -/
theorem continuous_identityExtension_symm (U : Opens X) {K : Set X}
    (hK : IsClosed K) (hKU : K ⊆ U) (R : P → U ≃ₜ U)
    (hR : Continuous (fun z : P × U => R z.1 z.2))
    (hRinv : Continuous (fun z : P × U => (R z.1).symm z.2))
    (hfix : ∀ p (x : U), x.val ∉ K → R p x = x) :
    Continuous (fun z : P × X =>
      (identityExtension U hK hKU R hR hRinv hfix z.1).symm z.2) :=
  continuous_extendMap U hK hKU (fun q => (R q).symm) hRinv
    (fun q => symm_fix U (R q) (hfix q))

/-- Exact agreement on all of the original open subset, not just the carrier. -/
theorem identityExtension_apply_mem (U : Opens X) {K : Set X}
    (hK : IsClosed K) (hKU : K ⊆ U) (R : P → U ≃ₜ U)
    (hR : Continuous (fun z : P × U => R z.1 z.2))
    (hRinv : Continuous (fun z : P × U => (R z.1).symm z.2))
    (hfix : ∀ p (x : U), x.val ∉ K → R p x = x) (p : P) {x : X} (hx : x ∈ U) :
    identityExtension U hK hKU R hR hRinv hfix p x = (R p ⟨x, hx⟩).val :=
  extendMap_of_mem U (R p) hx

/-- The inverse also agrees on the whole original open subset. -/
theorem identityExtension_symm_apply_mem (U : Opens X) {K : Set X}
    (hK : IsClosed K) (hKU : K ⊆ U) (R : P → U ≃ₜ U)
    (hR : Continuous (fun z : P × U => R z.1 z.2))
    (hRinv : Continuous (fun z : P × U => (R z.1).symm z.2))
    (hfix : ∀ p (x : U), x.val ∉ K → R p x = x) (p : P) {x : X} (hx : x ∈ U) :
    (identityExtension U hK hKU R hR hRinv hfix p).symm x =
      ((R p).symm ⟨x, hx⟩).val :=
  extendMap_of_mem U (R p).symm hx

/-- Both directions fix the entire complement of the closed carrier. -/
theorem identityExtension_fix (U : Opens X) {K : Set X}
    (hK : IsClosed K) (hKU : K ⊆ U) (R : P → U ≃ₜ U)
    (hR : Continuous (fun z : P × U => R z.1 z.2))
    (hRinv : Continuous (fun z : P × U => (R z.1).symm z.2))
    (hfix : ∀ p (x : U), x.val ∉ K → R p x = x) (p : P) {x : X} (hx : x ∉ K) :
    identityExtension U hK hKU R hR hRinv hfix p x = x ∧
      (identityExtension U hK hKU R hR hRinv hfix p).symm x = x :=
  ⟨extendMap_fix U (R p) (hfix p) hx,
    extendMap_fix U (R p).symm (symm_fix U (R p) (hfix p)) hx⟩

/-- Every identity parameter is preserved as equality of ambient homeomorphisms. -/
theorem identityExtension_eq_refl (U : Opens X) {K : Set X}
    (hK : IsClosed K) (hKU : K ⊆ U) (R : P → U ≃ₜ U)
    (hR : Continuous (fun z : P × U => R z.1 z.2))
    (hRinv : Continuous (fun z : P × U => (R z.1).symm z.2))
    (hfix : ∀ p (x : U), x.val ∉ K → R p x = x) {p : P}
    (hp : R p = Homeomorph.refl U) :
    identityExtension U hK hKU R hR hRinv hfix p = Homeomorph.refl X := by
  apply Homeomorph.ext
  intro x
  by_cases hx : x ∈ U
  · rw [identityExtension_apply_mem U hK hKU R hR hRinv hfix p hx, hp]
    rfl
  · exact extendMap_of_not_mem U (R p) hx

/-- Source-to-ambient bridge: an actual supported homeomorphism family on `U`
has an actual jointly continuous ambient extension with all exact agreements.
The output is constructed above; no extension or inverse certificate is input. -/
theorem exists_identityExtension (U : Opens X) {K : Set X}
    (hK : IsClosed K) (hKU : K ⊆ U) (R : P → U ≃ₜ U)
    (hR : Continuous (fun z : P × U => R z.1 z.2))
    (hRinv : Continuous (fun z : P × U => (R z.1).symm z.2))
    (hfix : ∀ p (x : U), x.val ∉ K → R p x = x) :
    ∃ S : P → X ≃ₜ X,
      Continuous (fun z : P × X => S z.1 z.2) ∧
      Continuous (fun z : P × X => (S z.1).symm z.2) ∧
      (∀ p (x : X) (hx : x ∈ U), S p x = (R p ⟨x, hx⟩).val) ∧
      (∀ p (x : X) (hx : x ∈ U), (S p).symm x = ((R p).symm ⟨x, hx⟩).val) ∧
      (∀ p (x : X), x ∉ K → S p x = x ∧ (S p).symm x = x) ∧
      (∀ p, R p = Homeomorph.refl U → S p = Homeomorph.refl X) := by
  refine ⟨identityExtension U hK hKU R hR hRinv hfix,
    continuous_identityExtension U hK hKU R hR hRinv hfix,
    continuous_identityExtension_symm U hK hKU R hR hRinv hfix,
    ?_, ?_, ?_, ?_⟩
  · exact fun p x hx => identityExtension_apply_mem U hK hKU R hR hRinv hfix p hx
  · exact fun p x hx => identityExtension_symm_apply_mem U hK hKU R hR hRinv hfix p hx
  · exact fun p x hx => identityExtension_fix U hK hKU R hR hRinv hfix p hx
  · exact fun p hp => identityExtension_eq_refl U hK hKU R hR hRinv hfix hp

end OpenSubsetHomeomorph
