import AnnularMajorantTarget
import Mathlib.Topology.LocallyFinite
noncomputable section
set_option autoImplicit false
namespace Poincare4D.AnnularLayers
open Set Topology
variable {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem paste_closed (R : ι → Set X) (S : ι → Set Y)
    (hR : ∀ i, IsClosed (R i)) (hS : ∀ i, IsClosed (S i))
    (cR : ⋃ i, R i = univ) (cS : ⋃ i, S i = univ)
    (lR : LocallyFinite R) (lS : LocallyFinite S)
    (e : ∀ i, ↥(R i) ≃ₜ ↥(S i))
    (agree : ∀ i j x (hi : x ∈ R i) (hj : x ∈ R j),
      (e i ⟨x,hi⟩ : Y) = (e j ⟨x,hj⟩ : Y))
    (reflect : ∀ i j (x : ↥(R i)), (e i x : Y) ∈ S j → (x : X) ∈ R j) :
    ∃ H : X ≃ₜ Y, ∀ i (x : ↥(R i)), H x = (e i x : Y) := by
  classical
  have cr : ∀ x : X, ∃ i, x ∈ R i := fun x => mem_iUnion.1 (cR ▸ mem_univ x)
  have cs : ∀ y : Y, ∃ i, y ∈ S i := fun y => mem_iUnion.1 (cS ▸ mem_univ y)
  let f : X → Y := fun x => (e (cr x).choose ⟨x,(cr x).choose_spec⟩ : Y)
  have hf : ∀ i (x : ↥(R i)), f x = (e i x : Y) := by
    intro i x
    exact agree _ i x (cr x).choose_spec x.2
  have hfi : Function.Injective f := by
    intro x y he
    obtain ⟨i,hi⟩ := cr x
    obtain ⟨j,hj⟩ := cr y
    have hey : f y ∈ S j := by rw [hf j ⟨y,hj⟩]; exact (e j ⟨y,hj⟩).2
    have hxj : x ∈ R j := reflect i j ⟨x,hi⟩ (by rw [← hf i ⟨x,hi⟩,he]; exact hey)
    have he' : e j ⟨x,hxj⟩ = e j ⟨y,hj⟩ := Subtype.ext (by simpa [← hf j ⟨x,hxj⟩,← hf j ⟨y,hj⟩] using he)
    exact congrArg Subtype.val (e j |>.injective he')
  have hfs : Function.Surjective f := by
    intro y
    obtain ⟨i,hi⟩ := cs y
    obtain ⟨x,hx⟩ := (e i).surjective ⟨y,hi⟩
    exact ⟨x,(hf i x).trans (congrArg Subtype.val hx)⟩
  let E : X ≃ Y := Equiv.ofBijective f ⟨hfi,hfs⟩
  have hE : ∀ i (y : ↥(S i)), E.symm y = ((e i).symm y : X) := by
    intro i y
    apply E.injective
    rw [E.apply_symm_apply]
    change (y : Y) = f ((e i).symm y)
    rw [hf i,Homeomorph.apply_symm_apply]
  have hc : Continuous f := lR.continuous cR hR (fun i => by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (R i).domRestrict f = fun x => (e i x : Y) := funext (hf i)
    rw [he]
    exact continuous_subtype_val.comp (e i).continuous)
  have hci : Continuous E.symm := lS.continuous cS hS (fun i => by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (S i).domRestrict E.symm = fun y => ((e i).symm y : X) := funext (hE i)
    rw [he]
    exact continuous_subtype_val.comp (e i).symm.continuous)
  exact ⟨{E with continuous_toFun := hc, continuous_invFun := hci},hf⟩
end Poincare4D.AnnularLayers
