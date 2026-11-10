import RestrictionTopology
noncomputable section
set_option autoImplicit false
namespace Poincare4D.HandleMajorantRestriction
open Set Topology Filter Metric
open Poincare4D.IdealHandleModel

theorem complementExtension_holds : ComplementExtensionStatement := by
  intro X Y mX mY q hc hcl hsur A hA hi h herr
  classical
  have hsat := singleton_locus_saturated q A hi
  obtain ⟨himg,_⟩ := complement_saturated q hsur A hsat
  have hclosed : IsClosed (q '' A) := hcl A hA
  let f : X → Y := fun x => if hx : x ∈ A then q x else (h ⟨x,hx⟩ : Y)
  have hfA : ∀ a ∈ A, f a = q a := fun a ha => by simp [f,ha]
  have hfc : ∀ x : ↥Aᶜ, f x = (h x : Y) := fun x => by
    have hn : (x : X) ∉ A := x.2
    simp [f,hn]
  have hfm : ∀ x, f x ∈ q '' A ↔ x ∈ A := by
    intro x
    by_cases hx : x ∈ A
    · simp [hfA x hx,hx]
      exact ⟨x,hx,rfl⟩
    · rw [show f x = (h ⟨x,hx⟩ : Y) from hfc ⟨x,hx⟩]
      have hn : (h ⟨x,hx⟩ : Y) ∉ q '' A := by
        have hh := (h ⟨x,hx⟩).2
        exact (Set.ext_iff.1 himg _).1 hh
      simp [hx,hn]
  have hfi : Function.Injective f := by
    intro x y he
    by_cases hx : x ∈ A
    · have hy : y ∈ A := (hfm y).1 (he ▸ (hfm x).2 hx)
      have hq : q y = q x := by rw [← hfA y hy,← hfA x hx,he]
      exact (hi x hx y hq).symm
    · have hy : y ∉ A := fun hy => hx ((hfm x).1 (he ▸ (hfm y).2 hy))
      have hh : h ⟨x,hx⟩ = h ⟨y,hy⟩ := Subtype.ext (by simpa [← hfc ⟨x,hx⟩,← hfc ⟨y,hy⟩] using he)
      exact congrArg Subtype.val (h.injective hh)
  have hfs : Function.Surjective f := by
    intro y
    by_cases hy : y ∈ q '' A
    · obtain ⟨a,ha,rfl⟩ := hy
      exact ⟨a,hfA a ha⟩
    · have hy' : y ∈ q '' Aᶜ := by rwa [himg]
      obtain ⟨x,hx⟩ := h.surjective ⟨y,hy'⟩
      exact ⟨x,(hfc x).trans (congrArg Subtype.val hx)⟩
  have hdist : ∀ a ∈ A, ∀ x, dist (f x) (q a) ≤ 2 * dist (q x) (q a) := by
    intro a ha x
    by_cases hx : x ∈ A
    · rw [hfA x hx]
      nlinarith [(dist_nonneg : 0 ≤ dist (q x) (q a))]
    · have he := herr ⟨x,hx⟩ a ha
      have ht := dist_triangle (h ⟨x,hx⟩ : Y) (q x) (q a)
      rw [hfc ⟨x,hx⟩]
      rw [dist_comm (h ⟨x,hx⟩ : Y) (q x)] at ht
      change dist (q x) (h ⟨x,hx⟩ : Y) ≤ dist (q x) (q a) / 2 at he
      have hn : 0 ≤ dist (q x) (q a) := dist_nonneg
      linarith
  have hcontc : ContinuousOn f Aᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : Aᶜ.domRestrict f = fun x => (h x : Y) := funext hfc
    rw [he]
    exact continuous_subtype_val.comp h.continuous
  have hfcont : Continuous f := by
    apply continuous_iff_continuousAt.2
    intro a
    by_cases ha : a ∈ A
    · apply Metric.continuousAt_iff.2
      intro ε hε
      obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.1 (hc.continuousAt) (ε/2) (by positivity)
      refine ⟨δ,hδ,fun {x} hx => ?_⟩
      rw [hfA a ha]
      exact lt_of_le_of_lt (hdist a ha x) (by have := hd hx; linarith)
    · exact (hcontc a ha).continuousAt (hA.isOpen_compl.mem_nhds ha)
  let e : X ≃ Y := Equiv.ofBijective f ⟨hfi,hfs⟩
  have heq : ∀ x, e x = f x := fun _ => rfl
  have hes : ∀ x : ↥Aᶜ, e.symm (h x : Y) = x := by
    intro x
    apply e.injective
    rw [e.apply_symm_apply]
    exact (hfc x).symm
  have heA : ∀ a ∈ A, e.symm (q a) = a := by
    intro a ha
    apply e.injective
    rw [e.apply_symm_apply]
    exact (hfA a ha).symm
  have hecc : ContinuousOn e.symm (q '' Aᶜ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (q '' Aᶜ).domRestrict e.symm = fun y => (h.symm y : X) := by
      funext y
      obtain ⟨x,rfl⟩ := h.surjective y
      change e.symm (h x : Y) = (h.symm (h x) : X)
      simpa using hes x
    rw [he]
    exact continuous_subtype_val.comp h.symm.continuous
  have hecont : Continuous e.symm := by
    apply continuous_iff_continuousAt.2
    intro y
    by_cases hy : y ∈ q '' A
    · obtain ⟨a,ha,rfl⟩ := hy
      apply Metric.continuousAt_iff.2
      intro ε hε
      have hnear : ∀ᶠ z in 𝓝 (q a), ∀ x ∈ q ⁻¹' {z}, dist x a < ε :=
        hcl.eventually_nhds_fiber (q a) (by
          intro x hx
          have hx' : x = a := hi a ha x hx
          subst x
          exact Metric.ball_mem_nhds a hε)
      obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.1 hnear
      refine ⟨δ/2,by positivity,fun {z} hz => ?_⟩
      rw [heA a ha]
      have hxq : dist (q (e.symm z)) (q a) < δ := by
        by_cases hx : e.symm z ∈ A
        · have hef : q (e.symm z) = z := (hfA _ hx).symm.trans (e.apply_symm_apply z)
          rw [hef]
          linarith
        · have hh := herr ⟨e.symm z,hx⟩ a ha
          have hef : (h ⟨e.symm z,hx⟩ : Y) = z := (hfc ⟨e.symm z,hx⟩).symm.trans (e.apply_symm_apply z)
          rw [hef] at hh
          have ht := dist_triangle (q (e.symm z)) z (q a)
          linarith
      exact hd hxq (e.symm z) rfl
    · have hyc : y ∈ q '' Aᶜ := by rwa [himg]
      exact (hecc y hyc).continuousAt ((himg ▸ hclosed.isOpen_compl).mem_nhds hyc)
  exact ⟨{e with continuous_toFun := hfcont, continuous_invFun := hecont},hfc,hfA⟩
end Poincare4D.HandleMajorantRestriction
