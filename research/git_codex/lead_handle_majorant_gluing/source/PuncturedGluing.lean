import ControlledPaste

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealHandleModel
open Set Metric Topology
open Poincare4D.IdealWholeModel

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

theorem image_compl_fibre (q : X → Y) (hs : Function.Surjective q) (C : Set X) (y₀ : Y)
    (hf : q ⁻¹' {y₀} = C) : q '' Cᶜ = {y₀}ᶜ := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩ he
    apply hx
    rw [← hf]
    exact he
  · intro hy
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨x,fun hx => hy (by rw [← hf] at hx; exact hx),rfl⟩

theorem closed_imageRestriction (q : X → Y) (hq : IsClosedMap q) (U : Set X)
    (hsat : q ⁻¹' (q '' U) = U) : IsClosedMap (imageRestriction q U) := by
  let e : ↥U ≃ₜ ↥(q ⁻¹' (q '' U)) := Homeomorph.setCongr hsat.symm
  have he : imageRestriction q U = (q '' U).restrictPreimage q ∘ e := rfl
  rw [he]
  exact (hq.restrictPreimage (q '' U)).comp e.isClosedMap

theorem punctured_gluing (q : X → Y) (hc : Continuous q) (hclosed : IsClosedMap q)
    (hsur : Function.Surjective q) (C U A : Set X) (y₀ : Y) (hf : q ⁻¹' {y₀} = C)
    (hC : C.Nonempty) (hUC : Disjoint U C) (hU : IsOpen U) (hV : IsOpen (q '' U))
    (hsat : q ⁻¹' (q '' U) = U)
    (hsingle : ∀ x, x ∉ C → x ∉ U → ∀ z, q z = q x → z = x)
    (happ : MajorantNearHomeomorphismRel (imageRestriction q U) (Subtype.val ⁻¹' A)) :
    MajorantNearHomeomorphismRel (imageRestriction q Cᶜ) (Subtype.val ⁻¹' A) := by
  intro η hη hp
  classical
  have huC : ∀ x : ↥U, (x : X) ∉ C := fun x => fun hx => Set.disjoint_left.1 hUC x.2 hx
  have hy₀ : y₀ ∉ q '' U := by
    rintro ⟨x,hx,hxy⟩
    have hxC : x ∈ C := by rw [← hf]; exact hxy
    exact Set.disjoint_left.1 hUC hx hxC
  have hN : Uᶜ.Nonempty := by
    obtain ⟨x,hx⟩ := hC
    exact ⟨x,fun hxU => Set.disjoint_left.1 hUC hxU hx⟩
  have hNV : (q '' U)ᶜ.Nonempty := ⟨y₀,hy₀⟩
  let inc : ↥U → ↥Cᶜ := fun x => ⟨x,huC x⟩
  have hi : Continuous inc := continuous_subtype_val.subtype_mk _
  let δ : ↥U → ℝ := fun x => min (η (inc x))
    (min (infDist (x : X) Uᶜ) (infDist (q x) (q '' U)ᶜ / 2))
  have hd : Continuous δ := (hη.comp hi).min
    (((continuous_infDist_pt Uᶜ).comp continuous_subtype_val).min
      (((continuous_infDist_pt (q '' U)ᶜ).comp (hc.comp continuous_subtype_val)).div_const 2))
  have hdp : ∀ x, 0 < δ x := by
    intro x
    apply lt_min (hp _)
    apply lt_min
    · exact (hU.isClosed_compl.notMem_iff_infDist_pos hN).1 (not_not.mpr x.2)
    · apply half_pos
      exact (hV.isClosed_compl.notMem_iff_infDist_pos hNV).1 (not_not.mpr ⟨x,x.2,rfl⟩)
  obtain ⟨h,he,hfix⟩ := happ δ hd hdp
  have herr : ∀ x : ↥U, dist (q x) (h x : Y) < δ x := he
  have hsbound : ∀ x : ↥U, ∀ z : X, z ∉ U → dist (q x) (h x : Y) ≤ dist (x : X) z := by
    intro x z hz
    exact (le_of_lt (herr x)).trans ((min_le_right _ _).trans
      ((min_le_left _ _).trans (infDist_le_dist_of_mem hz)))
  have htbound : ∀ x : ↥U, ∀ y : Y, y ∉ q '' U → dist (q x) (h x : Y) ≤ dist (q x) y / 2 := by
    intro x y hy
    exact (le_of_lt (herr x)).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (div_le_div_of_nonneg_right (infDist_le_dist_of_mem hy) (by norm_num))))
  let H := pasteAnnulus q U h
  have hcont : Continuous H := paste_continuous q hc U hU h hsbound
  have hcl : IsClosedMap H := paste_closed q hclosed U hV hsat h htbound
  have hS : Function.Surjective H := by
    intro y
    by_cases hy : y ∈ q '' U
    · obtain ⟨x,hx⟩ := h.surjective ⟨y,hy⟩
      exact ⟨x,(paste_inside q U h x).trans (congrArg Subtype.val hx)⟩
    · obtain ⟨x,rfl⟩ := hsur y
      have hx : x ∉ U := fun hx => hy ⟨x,hx,rfl⟩
      exact ⟨x,paste_outside q U h hx⟩
  have hF : H ⁻¹' {y₀} = C := by
    ext x
    by_cases hx : x ∈ U
    · have hn : H x ≠ y₀ := by
        intro heq
        have hh : H x ∈ q '' U := (paste_preimage q U h hsat x).2 hx
        exact hy₀ (heq ▸ hh)
      have hxC : x ∉ C := huC ⟨x,hx⟩
      simp only [mem_preimage,mem_singleton_iff,hn,hxC]
    · change H x = y₀ ↔ x ∈ C
      change pasteAnnulus q U h x = y₀ ↔ x ∈ C
      rw [paste_outside q U h hx,← hf]
      rfl
  have hsatH : H ⁻¹' (H '' Cᶜ) = Cᶜ := by
    rw [image_compl_fibre H hS C y₀ hF,preimage_compl,hF]
  have hI : Function.Injective (imageRestriction H Cᶜ) := by
    intro x z heq
    have heq' : H x = H z := congrArg Subtype.val heq
    apply Subtype.ext
    change (x : X) = (z : X)
    by_cases hxU : (x : X) ∈ U
    · have hzU : (z : X) ∈ U := (paste_preimage q U h hsat z).1 (by
        change H z ∈ q '' U
        rw [← heq']
        exact (paste_preimage q U h hsat x).2 hxU)
      have hh : h ⟨x,hxU⟩ = h ⟨z,hzU⟩ := Subtype.ext (by
        have hxH := paste_inside q U h (⟨x,hxU⟩ : ↥U)
        have hzH := paste_inside q U h (⟨z,hzU⟩ : ↥U)
        exact hxH.symm.trans (heq'.trans hzH))
      exact congrArg (fun u : ↥U => (u : X)) (h.injective hh)
    · have hzU : (z : X) ∉ U := by
        intro hzU
        apply hxU
        apply (paste_preimage q U h hsat x).1
        change H x ∈ q '' U
        rw [heq']
        exact (paste_preimage q U h hsat z).2 hzU
      have hqeq : q z = q x := by
        simpa only [show H = pasteAnnulus q U h from rfl,paste_outside q U h hxU,paste_outside q U h hzU] using heq'.symm
      exact (hsingle x x.2 hxU z hqeq).symm
  have hR : Function.Surjective (imageRestriction H Cᶜ) := by
    rintro ⟨y,⟨x,hx,hxy⟩⟩
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
  let e := (Equiv.ofBijective (imageRestriction H Cᶜ) ⟨hI,hR⟩).toHomeomorphOfContinuousClosed
    ((hcont.comp continuous_subtype_val).subtype_mk _) (closed_imageRestriction H hcl Cᶜ hsatH)
  have hIm : H '' Cᶜ = q '' Cᶜ := (image_compl_fibre H hS C y₀ hF).trans (image_compl_fibre q hsur C y₀ hf).symm
  let e' := e.trans (Homeomorph.setCongr hIm)
  refine ⟨e',fun x => ?_,fun x hx => ?_⟩
  · change dist (q x) (H x) < η x
    by_cases hxU : (x : X) ∈ U
    · change dist (q x) (pasteAnnulus q U h x) < η x
      rw [show (x : X) = (⟨x,hxU⟩ : ↥U).val from rfl,paste_inside]
      exact lt_of_lt_of_le (herr ⟨x,hxU⟩) (min_le_left _ _)
    · change dist (q x) (pasteAnnulus q U h x) < η x
      rw [paste_outside q U h hxU,dist_self]
      exact hp x
  · apply Subtype.ext
    change H x = q x
    by_cases hxU : (x : X) ∈ U
    · change pasteAnnulus q U h x = q x
      rw [show (x : X) = (⟨x,hxU⟩ : ↥U).val from rfl,paste_inside]
      exact congrArg Subtype.val (hfix ⟨x,hxU⟩ hx)
    · exact paste_outside q U h hxU
end Poincare4D.IdealHandleModel
