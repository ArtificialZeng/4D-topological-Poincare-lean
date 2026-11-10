import MajorantRestrictionPlan
import Mathlib.Topology.LocalAtTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.HandleMajorantRestriction
open Set Topology
open Poincare4D.IdealWholeModel Poincare4D.IdealHandleModel
variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

theorem imageRestriction_surjective (q : X → Y) (U : Set X) :
    Function.Surjective (imageRestriction q U) := by
  rintro ⟨y,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

theorem imageRestriction_proper (q : X → Y) (hp : IsProperMap q)
    (U : Set X) (hsat : q ⁻¹' (q '' U) = U) : IsProperMap (imageRestriction q U) := by
  have hr := hp.restrictPreimage (q '' U)
  exact hr.comp (Homeomorph.setCongr hsat.symm).isProperMap

theorem restrictionTopology_holds : RestrictionTopologyStatement := by
  intro X Y mX mY q hp hq U hU hsat
  have hr := imageRestriction_proper q hp U hsat
  exact ⟨hq.isOpen_preimage.mp (by rwa [hsat]),
    hr.isClosedMap.isQuotientMap hr.continuous (imageRestriction_surjective q U),hr⟩

theorem singleton_locus_saturated (q : X → Y) (A : Set X)
    (hi : ∀ x ∈ A, ∀ y, q y = q x → y = x) : q ⁻¹' (q '' A) = A := by
  ext y
  constructor
  · rintro ⟨x,hx,he⟩
    exact (hi x hx y he.symm) ▸ hx
  · exact fun hy => ⟨y,hy,rfl⟩

theorem complement_saturated (q : X → Y) (hq : Function.Surjective q) (A : Set X)
    (hs : q ⁻¹' (q '' A) = A) :
    q '' Aᶜ = (q '' A)ᶜ ∧ q ⁻¹' (q '' Aᶜ) = Aᶜ := by
  have he : q '' Aᶜ = (q '' A)ᶜ := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩ hy
      exact hx (hs ▸ hy)
    · intro hy
      obtain ⟨x,rfl⟩ := hq y
      exact ⟨x,fun hx => hy ⟨x,hx,rfl⟩,rfl⟩
  exact ⟨he,by rw [he,preimage_compl,hs]⟩

theorem majorant_forget_relative (q : X → Y) {A : Set X}
    (h : MajorantNearHomeomorphismRel q A) : MajorantNearHomeomorphismRel q ∅ := by
  intro η hη hp
  obtain ⟨e,he,_⟩ := h η hη hp
  exact ⟨e,he,by simp⟩

end Poincare4D.HandleMajorantRestriction
