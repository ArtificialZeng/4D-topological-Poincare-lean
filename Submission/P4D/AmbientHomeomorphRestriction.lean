import Submission.P4D.Port436
import Mathlib.Topology.Homeomorph.Lemmas

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-!
Restriction of a supported total homeomorphism to an ambient subset.
The invariant subset is deduced from the actual pointwise support condition.
No openness, compactness, dimension, or local compactness is needed here.
-/

open Set

namespace AmbientHomeomorphRestriction

variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]

/-- A homeomorphism fixed off `T` preserves every set containing `T`. -/
theorem mem_iff_of_fixed_compl (h : X ≃ₜ X) {T Ω : Set X}
    (hT : T ⊆ Ω) (hfix : EqOn h id Tᶜ) (x : X) : h x ∈ Ω ↔ x ∈ Ω := by
  constructor
  · intro hx
    by_contra hxo
    have hxT : x ∉ T := fun ht => hxo (hT ht)
    exact hxo (by simpa only [hfix hxT, id_eq] using hx)
  · intro hx
    by_contra hxo
    have hxT : h x ∉ T := fun ht => hxo (hT ht)
    have he : h x = x := h.injective (hfix hxT)
    apply hxo
    rw [he]
    exact hx

/-- The inverse preserves the same set; this is a consequence, not an input. -/
theorem symm_mem_iff_of_fixed_compl (h : X ≃ₜ X) {T Ω : Set X}
    (hT : T ⊆ Ω) (hfix : EqOn h id Tᶜ) (x : X) : h.symm x ∈ Ω ↔ x ∈ Ω := by
  simpa only [h.apply_symm_apply] using
    (mem_iff_of_fixed_compl h hT hfix (h.symm x)).symm

/-- Restriction of the original homeomorphism, with preservation proved from support. -/
def restrict (h : X ≃ₜ X) {T Ω : Set X}
    (hT : T ⊆ Ω) (hfix : EqOn h id Tᶜ) : Ω ≃ₜ Ω :=
  h.subtype (fun x => (mem_iff_of_fixed_compl h hT hfix x).symm)

/-- The usual product with a subtype, with its literal product topology. -/
def productSubtype (Ω : Set X) : (P × Ω) ≃ₜ {z : P × X // z.2 ∈ Ω} where
  toFun z := ⟨(z.1,z.2.val),z.2.property⟩
  invFun z := (z.val.1,⟨z.val.2,z.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun := continuous_subtype_val.fst.prodMk
    (continuous_subtype_val.snd.subtype_mk _)

/-- A supported parameter-preserving total homeomorphism restricts to the same
parameter space times the actual ambient subset. -/
def restrictFamily (G : (P × X) ≃ₜ (P × X)) {T Ω : Set X}
    (hparam : ∀ z, (G z).1 = z.1)
    (hfix : ∀ p x, x ∉ T → (G (p,x)).2 = x) (hT : T ⊆ Ω) :
    (P × Ω) ≃ₜ (P × Ω) :=
  (productSubtype Ω).trans ((restrict G (T := {z | z.2 ∈ T})
    (Ω := {z | z.2 ∈ Ω}) (fun _ hz => hT hz)
    (fun z hz => Prod.ext (hparam z) (hfix z.1 z.2 hz))).trans
      (productSubtype Ω).symm)

/-- The restricted operator is the original operator at every physical point. -/
theorem restrictFamily_apply (G : (P × X) ≃ₜ (P × X)) {T Ω : Set X}
    (hparam : ∀ z, (G z).1 = z.1)
    (hfix : ∀ p x, x ∉ T → (G (p,x)).2 = x) (hT : T ⊆ Ω) (z : P × Ω) :
    ((restrictFamily G hparam hfix hT z).1,
      ((restrictFamily G hparam hfix hT z).2 : X)) = G (z.1,z.2.val) := rfl

/-- The inverse is also literally the restriction of the original inverse. -/
theorem restrictFamily_symm_apply (G : (P × X) ≃ₜ (P × X)) {T Ω : Set X}
    (hparam : ∀ z, (G z).1 = z.1)
    (hfix : ∀ p x, x ∉ T → (G (p,x)).2 = x) (hT : T ⊆ Ω) (z : P × Ω) :
    (((restrictFamily G hparam hfix hT).symm z).1,
      (((restrictFamily G hparam hfix hT).symm z).2 : X)) =
        G.symm (z.1,z.2.val) := rfl

/-- The original parameter and every original fixed point are preserved. -/
theorem restrictFamily_properties (G : (P × X) ≃ₜ (P × X)) {T Ω : Set X}
    (hparam : ∀ z, (G z).1 = z.1)
    (hfix : ∀ p x, x ∉ T → (G (p,x)).2 = x) (hT : T ⊆ Ω) :
    (∀ z, (restrictFamily G hparam hfix hT z).1 = z.1) ∧
    (∀ p (x : Ω), (G (p,x.val)).2 = x.val →
      (restrictFamily G hparam hfix hT (p,x)).2 = x) := by
  constructor
  · intro z
    exact hparam (z.1,z.2.val)
  · intro p x hx
    exact Subtype.ext hx

end AmbientHomeomorphRestriction
