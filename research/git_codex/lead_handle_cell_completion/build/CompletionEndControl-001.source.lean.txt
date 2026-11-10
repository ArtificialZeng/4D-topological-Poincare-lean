import IdealHandleTargets
import MajorantLocalization

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealHandleModel
open Set Metric Topology Function
open Poincare4D.IdealWholeModel

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

theorem punctured_image (q : X → Y) (hs : Surjective q) (C : Set X) (y₀ : Y)
    (hf : q ⁻¹' {y₀} = C) : q '' Cᶜ = {y₀}ᶜ := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩ he
    exact hx (hf ▸ he)
  · intro hy
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨x,fun hx => hy (by simpa only [← hf,mem_preimage] using hx),rfl⟩

/-- Extend a punctured homeomorphism by the deleted value on the entire fibre. -/
def completePunctured (C : Set X) (y₀ : Y) (h : ↥Cᶜ ≃ₜ ↥(({y₀} : Set Y)ᶜ)) (x : X) : Y :=
  by
  classical
  exact if hx : x ∈ C then y₀ else h ⟨x,hx⟩

theorem completePunctured_on (C : Set X) (y₀ : Y) (h : ↥Cᶜ ≃ₜ ↥(({y₀} : Set Y)ᶜ))
    {x : X} (hx : x ∈ C) : completePunctured C y₀ h x = y₀ := by
  simp [completePunctured,hx]

theorem completePunctured_off (C : Set X) (y₀ : Y) (h : ↥Cᶜ ≃ₜ ↥(({y₀} : Set Y)ᶜ))
    {x : X} (hx : x ∉ C) : completePunctured C y₀ h x = h ⟨x,hx⟩ := by
  simp [completePunctured,hx]

theorem completePunctured_fibre (C : Set X) (y₀ : Y) (h : ↥Cᶜ ≃ₜ ↥(({y₀} : Set Y)ᶜ)) :
    completePunctured C y₀ h ⁻¹' {y₀} = C := by
  ext x
  by_cases hx : x ∈ C
  · simp [completePunctured,hx]
  · simp only [mem_preimage,mem_singleton_iff,completePunctured_off C y₀ h hx]
    exact iff_of_false (h ⟨x,hx⟩).2 hx

theorem completePunctured_singleton (C : Set X) (y₀ : Y) (h : ↥Cᶜ ≃ₜ ↥(({y₀} : Set Y)ᶜ))
    (y : Y) (hy : y ≠ y₀) : (completePunctured C y₀ h ⁻¹' {y}).Subsingleton := by
  intro x hx z hz
  have hxC : x ∉ C := by
    intro hxC
    have := completePunctured_on C y₀ h hxC
    exact hy (hx.symm.trans this)
  have hzC : z ∉ C := by
    intro hzC
    have := completePunctured_on C y₀ h hzC
    exact hy (hz.symm.trans this)
  exact congrArg Subtype.val (h.injective (Subtype.ext (by
    exact (completePunctured_off C y₀ h hxC).symm.trans
      (hx.trans (hz.symm.trans (completePunctured_off C y₀ h hzC))))))

theorem completePunctured_surjective (C : Set X) (hC : C.Nonempty) (y₀ : Y)
    (h : ↥Cᶜ ≃ₜ ↥(({y₀} : Set Y)ᶜ)) : Surjective (completePunctured C y₀ h) := by
  intro y
  by_cases hy : y = y₀
  · obtain ⟨x,hx⟩ := hC
    exact ⟨x,(completePunctured_on C y₀ h hx).trans hy.symm⟩
  · obtain ⟨x,hx⟩ := h.surjective ⟨y,hy⟩
    exact ⟨x,(completePunctured_off C y₀ h x.2).trans (congrArg Subtype.val hx)⟩

/-- The radial error bound controls the removed-cell end in both directions. -/
theorem completePunctured_radial_bound (q : X → Y) (C : Set X) (y₀ : Y)
    (hf : q ⁻¹' {y₀} = C) (h : ↥Cᶜ ≃ₜ ↥(({y₀} : Set Y)ᶜ))
    (hb : ∀ x : ↥Cᶜ, dist (q x) (h x) ≤ dist (q x) y₀ / 2) :
    ∀ x, dist (completePunctured C y₀ h x) y₀ ≤ 2 * dist (q x) y₀ ∧
      dist (q x) y₀ ≤ 2 * dist (completePunctured C y₀ h x) y₀ := by
  intro x
  by_cases hx : x ∈ C
  · have hqx : q x = y₀ := by simpa only [← hf,mem_preimage,mem_singleton_iff] using hx
    simp [completePunctured_on C y₀ h hx,hqx]
  · rw [completePunctured_off C y₀ h hx]
    have hb' := hb ⟨x,hx⟩
    have h1 := dist_triangle (h ⟨x,hx⟩ : Y) (q x) y₀
    have h2 := dist_triangle (q x) (h ⟨x,hx⟩ : Y) y₀
    rw [dist_comm (h ⟨x,hx⟩ : Y) (q x)] at h1
    constructor <;> linarith [(dist_nonneg : 0 ≤ dist (q x) y₀)]

/-- No compactness of the ambient source is required for continuity at the cell. -/
theorem continuous_completePunctured (q : X → Y) (hq : Continuous q) (C : Set X)
    (hC : IsClosed C) (y₀ : Y) (hf : q ⁻¹' {y₀} = C)
    (h : ↥Cᶜ ≃ₜ ↥(({y₀} : Set Y)ᶜ))
    (hb : ∀ x : ↥Cᶜ, dist (q x) (h x) ≤ dist (q x) y₀ / 2) :
    Continuous (completePunctured C y₀ h) := by
  have hrad := completePunctured_radial_bound q C y₀ hf h hb
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ C
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hqx : q x = y₀ := by simpa only [← hf,mem_preimage,mem_singleton_iff] using hx
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.1 (hq.continuousAt) (ε/2) (by linarith)
    refine ⟨δ,hδ,fun z hz => ?_⟩
    have hd' := hd hz
    rw [hqx] at hd'
    rw [completePunctured_on C y₀ h hx]
    exact lt_of_le_of_lt (hrad z).1 (by linarith)
  · have hcont : ContinuousOn (completePunctured C y₀ h) Cᶜ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have he : Cᶜ.domRestrict (completePunctured C y₀ h) = fun z : ↥Cᶜ => (h z : Y) :=
        funext fun z => completePunctured_off C y₀ h z.2
      rw [he]
      exact continuous_subtype_val.comp h.continuous
    exact hcont.continuousAt (hC.isOpen_compl.mem_nhds hx)

end Poincare4D.IdealHandleModel
