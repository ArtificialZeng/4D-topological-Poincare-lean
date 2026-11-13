import BetaSphereBridgeTarget
import Mathlib.Topology.LocalAtTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.BetaSphereBridge
open Set Metric Topology

universe u v
variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

def pasteAnnulus (q : X → Y) (U : Set X) (h : ↥U ≃ₜ ↥(q '' U)) (x : X) : Y := by
  classical
  exact if hx : x ∈ U then (h ⟨x,hx⟩ : Y) else q x

theorem paste_inside (q : X → Y) (U : Set X) (h : ↥U ≃ₜ ↥(q '' U)) (x : ↥U) :
    pasteAnnulus q U h x = (h x : Y) := by simp [pasteAnnulus,x.property]

theorem paste_outside (q : X → Y) (U : Set X) (h : ↥U ≃ₜ ↥(q '' U))
    {x : X} (hx : x ∉ U) : pasteAnnulus q U h x = q x := by simp [pasteAnnulus,hx]

theorem paste_preimage (q : X → Y) (U : Set X) (h : ↥U ≃ₜ ↥(q '' U))
    (hsat : q ⁻¹' (q '' U) = U) (x : X) : pasteAnnulus q U h x ∈ q '' U ↔ x ∈ U := by
  by_cases hx : x ∈ U
  · rw [show x = (⟨x,hx⟩ : ↥U).val from rfl,paste_inside]
    exact iff_of_true (h ⟨x,hx⟩).property hx
  · rw [paste_outside q U h hx]
    change x ∈ q ⁻¹' (q '' U) ↔ x ∈ U
    rw [hsat]

theorem paste_continuous (q : X → Y) (hc : Continuous q) (U : Set X) (hU : IsOpen U)
    (h : ↥U ≃ₜ ↥(q '' U))
    (hsmall : ∀ x : ↥U, ∀ z : X, z ∉ U → dist (q x) (h x : Y) ≤ dist (x : X) z) :
    Continuous (pasteAnnulus q U h) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · have hcc : ContinuousOn (pasteAnnulus q U h) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have he : U.domRestrict (pasteAnnulus q U h) = fun z : U => (h z : Y) := funext (paste_inside q U h)
      rw [he]
      exact continuous_subtype_val.comp h.continuous
    exact (hcc x hx).continuousAt (hU.mem_nhds hx)
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.1 hc.continuousAt (ε/2) (by positivity)
    refine ⟨min δ (ε/2),lt_min hδ (by positivity),fun z hz => ?_⟩
    rw [paste_outside q U h hx]
    have hzδ := hd (lt_of_lt_of_le hz (min_le_left _ _))
    by_cases hzU : z ∈ U
    · rw [show z = (⟨z,hzU⟩ : ↥U).val from rfl,paste_inside]
      have he := hsmall ⟨z,hzU⟩ x hx
      have ht := dist_triangle (h ⟨z,hzU⟩ : Y) (q z) (q x)
      rw [dist_comm (h ⟨z,hzU⟩ : Y) (q z)] at ht
      have hzε := lt_of_lt_of_le hz (min_le_right δ (ε/2))
      linarith
    · rw [paste_outside q U h hzU]
      linarith

theorem paste_closed (q : X → Y) (hq : IsClosedMap q) (U : Set X)
    (hV : IsOpen (q '' U)) (hsat : q ⁻¹' (q '' U) = U) (h : ↥U ≃ₜ ↥(q '' U))
    (hsmall : ∀ x : ↥U, ∀ y : Y, y ∉ q '' U → dist (q x) (h x : Y) ≤ dist (q x) y / 2) :
    IsClosedMap (pasteAnnulus q U h) := by
  let H := pasteAnnulus q U h
  have hbound : ∀ x y, y ∉ q '' U → dist (q x) y ≤ 2 * dist (H x) y := by
    intro x y hy
    by_cases hx : x ∈ U
    · have he := hsmall ⟨x,hx⟩ y hy
      have ht := dist_triangle (q x) (h ⟨x,hx⟩ : Y) y
      change dist (q x) y ≤ 2 * dist (pasteAnnulus q U h x) y
      rw [show x = (⟨x,hx⟩ : ↥U).val from rfl,paste_inside]
      linarith
    · dsimp [H]
      rw [paste_outside q U h hx]
      linarith [@dist_nonneg Y _ (q x) y]
  intro D hD
  apply isClosed_of_closure_subset
  intro y hy
  by_cases hyV : y ∈ q '' U
  · by_contra hyD
    let O : Set ↥U := Subtype.val ⁻¹' Dᶜ
    let V : Set Y := Subtype.val '' (h '' O)
    have ho : IsOpen O := hD.isOpen_compl.preimage continuous_subtype_val
    have hv : IsOpen V := hV.isOpenEmbedding_subtypeVal.isOpenMap _ (h.isOpenMap _ ho)
    have hym : y ∈ V := by
      let z := h.symm ⟨y,hyV⟩
      have hz : (z : X) ∉ D := by
        intro hz
        apply hyD
        refine ⟨z,hz,?_⟩
        change pasteAnnulus q U h z = y
        rw [paste_inside]
        exact congrArg Subtype.val (h.apply_symm_apply ⟨y,hyV⟩)
      exact ⟨h z,⟨z,hz,rfl⟩,congrArg Subtype.val (h.apply_symm_apply ⟨y,hyV⟩)⟩
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.1 (hv.mem_nhds hym)
    obtain ⟨w,⟨x,hx,hw⟩,hd⟩ := Metric.mem_closure_iff.1 hy ε hε
    have hwV : w ∈ V := hball (by simpa [mem_ball,dist_comm] using hd)
    obtain ⟨v,⟨z,hz,hzv⟩,hvw⟩ := hwV
    have hwq : w ∈ q '' U := by rw [← hvw]; exact v.2
    have hxU : x ∈ U := (paste_preimage q U h hsat x).1 (by change pasteAnnulus q U h x ∈ q '' U; rwa [hw])
    have hze : h z = h ⟨x,hxU⟩ := Subtype.ext (by
      rw [hzv,hvw,← hw]
      exact paste_inside q U h ⟨x,hxU⟩)
    have hzx := congrArg Subtype.val (h.injective hze)
    exact hz (hzx ▸ hx)
  · have hyq : y ∈ closure (q '' D) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨w,⟨x,hx,rfl⟩,hd⟩ := Metric.mem_closure_iff.1 hy (ε/2) (by positivity)
      refine ⟨q x,⟨x,hx,rfl⟩,?_⟩
      have hh := hbound x y hyV
      rw [dist_comm y (H x)] at hd
      rw [dist_comm]
      linarith
    obtain ⟨x,hx,hxy⟩ := (hq D hD).closure_eq ▸ hyq
    have hxU : x ∉ U := by intro hx'; exact hyV ⟨x,hx',hxy⟩
    exact ⟨x,hx,by change pasteAnnulus q U h x = y; rw [paste_outside q U h hxU,hxy]⟩
end Poincare4D.BetaSphereBridge
