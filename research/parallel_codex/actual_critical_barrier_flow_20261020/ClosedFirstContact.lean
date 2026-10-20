import ActualBarrierFieldTrace
import ActualRadialExteriorFlow
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualCriticalBarrierFlow

/-- A real first contact with a closed set, avoiding its prescribed open
subset. This compact-time minimum is the topological entrance argument used
below; neither a first-contact time nor a safe trajectory is assumed. -/
theorem exists_first_closed_contact
    {X : Type*} [TopologicalSpace X] (C O : Set X) (hC : IsClosed C) (hO : IsOpen O)
    (hOC : O ⊆ C) (γ : ℝ → X) (hγ : Continuous γ) (hzero : γ 0 ∉ C)
    {t : ℝ} (ht : 0≤t) (hhit : γ t∈C) :
    ∃s∈Ioc (0:ℝ) t, γ s∈C ∧ γ s∉O ∧ ∀u∈Ico (0:ℝ) s,γ u∉C := by
  let S : Set ℝ := Icc 0 t ∩ γ ⁻¹' C
  have hS : IsCompact S := isCompact_Icc.inter_right (hC.preimage hγ)
  obtain ⟨s,hs⟩ := hS.exists_isLeast ⟨t,⟨⟨ht,le_rfl⟩,hhit⟩⟩
  have hs0 : 0<s := by
    have hn := hs.1.1.1
    by_contra h
    have he : s=0 := le_antisymm (not_lt.mp h) hn
    exact hzero (he ▸ hs.1.2)
  have hbefore : ∀u∈Ico (0:ℝ) s, γ u∉C := by
    intro u hu hc
    have hsu := hs.2 ⟨⟨hu.1,hu.2.le.trans hs.1.1.2⟩,hc⟩
    exact (not_le_of_gt hu.2) hsu
  refine ⟨s,⟨hs0,hs.1.1.2⟩,hs.1.2,?_,hbefore⟩
  intro ho
  have hn : γ ⁻¹' O ∈ 𝓝 s := (hO.preimage hγ).mem_nhds ho
  obtain ⟨l,hl,hsub⟩ := exists_Ioc_subset_of_mem_nhds' hn hs0
  have hm : (l+s)/2∈Ioc l s := ⟨by linarith [hl.2],by linarith [hl.2]⟩
  exact hbefore ((l+s)/2) ⟨by linarith [hl.1],by linarith [hl.2]⟩
    (hOC (hsub hm))

end Poincare4D.ActualCriticalBarrierFlow
