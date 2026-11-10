import IdealAmbientLocalizationTarget
import Localization

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealWholeModel
open Set Topology
open Poincare4D.BingShrinking
variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

theorem glue_core_homeomorph (q : X → Y) (hc : Continuous q) (hs : Function.Surjective q)
    (hcl : IsClosedMap q) {K : Set X} (hK : SupportedIn q K)
    (e : ↥K ≃ₜ ↥(q '' K)) (hf : ∀ x : ↥K, (x : X) ∈ frontier K → (e x : Y) = q x) :
    ∃ h : X ≃ₜ Y, (∀ x : ↥K, h x = (e x : Y)) ∧ ∀ x, x ∉ K → h x = q x := by
  classical
  let f : X → Y := fun x => if hx : x ∈ K then (e ⟨x,hx⟩ : Y) else q x
  have hh : ∀ x (hx : x ∈ K), f x = (e ⟨x,hx⟩ : Y) := fun x hx => by simp only [f,hx,↓reduceDIte]
  have hcont : ContinuousOn f K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : K.domRestrict f = fun x : K => (e x : Y) := funext fun x => hh x x.2
    rw [he]
    exact continuous_subtype_val.comp e.continuous
  have hi : InjOn f K := by
    intro x hx y hy hxy
    rw [hh x hx,hh y hy] at hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
  have himg : f '' K = q '' K := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [hh x hx]
      exact (e ⟨x,hx⟩).2
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨z,hz⟩ := e.surjective ⟨q x,mem_image_of_mem q hx⟩
      exact ⟨z,z.2,by rw [hh z z.2,hz]⟩
  have hfr : ∀ x ∈ frontier K, f x = q x := by
    intro x hx
    have hxK := hK.isCompact.isClosed.frontier_subset hx
    rw [hh x hxK]
    exact hf ⟨x,hxK⟩ hx
  obtain ⟨h,heK,hec⟩ := glue_homeomorph q hc hs hcl hK f hcont hi himg hfr
  exact ⟨h,fun x => (heK x x.2).trans (hh x x.2),hec⟩

theorem majorant_of_supported_core (q : X → Y) (hc : Continuous q) (hs : Function.Surjective q)
    (hcl : IsClosedMap q) {K U A : Set X} (hK : SupportedIn q K) (hU : U ⊆ K)
    (hfr : Disjoint (frontier K) U)
    (hrel : NearHomeomorphismRel (restrictPiece q K) {x : K | (x : X) ∈ A ∪ Uᶜ}) :
    MajorantNearHomeomorphismRel q (A ∪ Uᶜ) := by
  intro η hη hp
  classical
  rcases K.eq_empty_or_nonempty with hE | hN
  · have hfr0 : ∀ x : ↥K, (x : X) ∈ frontier K → ((Homeomorph.refl ↥K) x : X) = x := by intros; rfl
    have hi : Function.Injective q := by
      intro x y hxy
      exact hK.singleton_of_notMem y (by simp [hE]) x hxy
    let h := (Equiv.ofBijective q ⟨hi,hs⟩).toHomeomorphOfContinuousClosed hc hcl
    exact ⟨h,fun x => by change dist (q x) (q x) < η x; simpa using hp x,fun _ _ => rfl⟩
  · obtain ⟨x,hx,hmin⟩ := hK.isCompact.exists_isMinOn hN hη.continuousOn
    obtain ⟨e,he,hfix⟩ := hrel (η x) (hp x)
    have hef : ∀ z : ↥K, (z : X) ∈ frontier K → (e z : Y) = q z := by
      intro z hz
      exact congrArg Subtype.val (hfix z (Or.inr (fun hzU => Set.disjoint_left.1 hfr hz hzU)))
    obtain ⟨h,hhK,hhc⟩ := glue_core_homeomorph q hc hs hcl hK e hef
    refine ⟨h,fun z => ?_,fun z hz => ?_⟩
    · by_cases hz : z ∈ K
      · rw [hhK ⟨z,hz⟩]
        exact lt_of_lt_of_le (he ⟨z,hz⟩) (hmin hz)
      · rw [hhc z hz,dist_self]
        exact hp z
    · by_cases hzK : z ∈ K
      · rw [hhK ⟨z,hzK⟩]
        exact congrArg Subtype.val (hfix ⟨z,hzK⟩ hz)
      · exact hhc z hzK
end Poincare4D.IdealWholeModel
