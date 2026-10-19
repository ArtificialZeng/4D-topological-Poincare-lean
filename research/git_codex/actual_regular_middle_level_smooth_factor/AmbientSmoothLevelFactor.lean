import ActualFullLevelSmoothStructure

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevelSmooth
open DifferentialGeometry.Manifold.RegularLevel

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  (A Bd : M → Prop) (D : ∀ x : {x : M // A x}, AmbientSmoothLevelChart I A Bd x)

/-- Actual chart formulas supply the reverse smooth-factor implication.
Smoothness of the ambient inclusion alone is not used to infer it. -/
theorem ambientSmoothLevel_contMDiffWithinAt_iff
    {F G X : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [TopologicalSpace X] [ChartedSpace G X]
    {n : WithTop ℕ∞} (hn : n≤∞)
    {f : X → {x : M // A x}} {s : Set X} {z : X} :
    let _ := ambientSmoothLevelChartedSpace I A Bd D
    ContMDiffWithinAt J (𝓡∂ 4) n f s z ↔
      ContMDiffWithinAt J I n (Subtype.val ∘ f) s z := by
  let _ := ambientSmoothLevelChartedSpace I A Bd D
  constructor
  · intro hf
    exact ((ambientSmoothLevel_inclusion_smooth I A Bd D).of_le hn).contMDiffAt.comp_contMDiffWithinAt z hf
  · intro hf
    have hind : Topology.IsInducing (Subtype.val : {x : M // A x} → M) := ⟨rfl⟩
    have hcont : ContinuousWithinAt f s z := hind.continuousWithinAt_iff.mpr hf.continuousWithinAt
    let C := D (f z)
    have ht : f ⁻¹' C.chart.source ∈ 𝓝[s] z :=
      hcont (C.chart.open_source.mem_nhds C.center_mem)
    have hforward : ContMDiffWithinAt J (𝓡∂ 4) n
        (C.forward ∘ Subtype.val ∘ f) s z := by
      have hc := (C.forward_smooth.of_le hn) (f z).val (C.source_domain (f z) C.center_mem)
      have hg := hc.comp z (hf.mono (inter_subset_left (t := f ⁻¹' C.chart.source)))
        (fun y hy => C.source_domain (f y) hy.2)
      exact hg.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin ht)
    rw [contMDiffWithinAt_iff_target]
    refine ⟨hcont,?_⟩
    have hmodel := ((𝓡∂ 4).contMDiff (n := n)).contMDiffAt.comp_contMDiffWithinAt z hforward
    apply hmodel.congr_of_eventuallyEq
    · filter_upwards [ht] with y hy
      change ((D (f z)).chart (f y)).val = (C.forward (f y).val).val
      exact congrArg Subtype.val (C.forward_eq (f y) hy).symm
    · change ((D (f z)).chart (f z)).val = (C.forward (f z).val).val
      exact congrArg Subtype.val (C.forward_eq (f z) C.center_mem).symm

end Poincare4D.ActualRegularMiddleLevelSmooth
