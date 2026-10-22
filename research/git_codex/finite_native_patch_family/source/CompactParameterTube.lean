import FinitePatchFamilyTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.FiniteNativePatchFamily

/-- Uniform compact tube from actual pointwise continuity and open membership.
No uniformly successful family neighborhood is an input. -/
theorem compact_parameter_open_tube
    {P Y Z : Type*} [TopologicalSpace P] [Zero P]
    [TopologicalSpace Y] [TopologicalSpace Z]
    (f : P × Y → Z) (K : Set Y) (hK : IsCompact K) (U : Set Z) (hU : IsOpen U)
    (hf : ∀x∈K,ContinuousAt f (0,x)) (hbase : ∀x∈K,f (0,x)∈U) :
    ∃ V : Set P,IsOpen V ∧ (0:P)∈V ∧ ∀v∈V,∀x∈K,f (v,x)∈U := by
  have hmem : f ⁻¹' U ∈ (𝓝 (0:P)) ×ˢ 𝓝ˢ K := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro x hx
    rw [←nhds_prod_eq]
    exact (hf x hx).preimage_mem_nhds (hU.mem_nhds (hbase x hx))
  obtain ⟨V₀,hV₀,W,hW,hsub⟩ := Filter.mem_prod_iff.mp hmem
  obtain ⟨V,hVV,hVo,h0V⟩ := _root_.mem_nhds_iff.mp hV₀
  refine ⟨V,hVo,h0V,?_⟩
  intro v hv x hx
  exact hsub ⟨hVV hv,subset_of_mem_nhdsSet hW hx⟩
end Poincare4D.FiniteNativePatchFamily
