import ActualHalfspaceCollarMaps

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCutCollarDiffeomorph
open ProperCobordism OriginalCountableMorseDecomposition NativeComparisonTransport
open ActualCompactSlabCorners

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- Initial smoothness of the SAME selected finite atlas on the literal slab.
The reverse implication uses the genuine ambient forward chart formulas,
not merely smoothness of the slab inclusion. -/
theorem finiteSlab_contMDiffWithinAt_iff (R : OriginalRealization U) (n m : ℕ)
    (A : FiniteMarkedSlabCornerAtlas R n m)
    {F G X : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [TopologicalSpace X] [ChartedSpace G X]
    {k : WithTop ℕ∞} (hk : k≤∞)
    {f : X → Slab R n m} {s : Set X} {z : X} :
    let _ := finiteSlabChartedSpace A
    ContMDiffWithinAt J cornerModel5 k f s z ↔
      ContMDiffWithinAt J nativeModel k (Subtype.val ∘ f) s z := by
  let _ := finiteSlabChartedSpace A
  constructor
  · intro hf
    exact ((finiteSlab_native_inclusion_smooth A).of_le hk).contMDiffAt.comp_contMDiffWithinAt z hf
  · intro hf
    have hind : Topology.IsInducing (Subtype.val : Slab R n m → CappedCylinder (U:Set P)) := ⟨rfl⟩
    have hcont : ContinuousWithinAt f s z := hind.continuousWithinAt_iff.mpr hf.continuousWithinAt
    let C := A.charts (A.selectedIndex (f z)).val (A.selectedIndex (f z)).property
    have hx : f z∈C.chart.source := mem_chart_source Corner5 (f z)
    have ht : f ⁻¹' C.chart.source ∈ 𝓝[s] z := hcont (C.chart.open_source.mem_nhds hx)
    have hforward : ContMDiffWithinAt J cornerModel5 k
        (C.forward ∘ Subtype.val ∘ f) s z := by
      have hc := (C.forward_smooth.of_le hk) (f z).val (C.source_domain (f z) hx)
      have hg := hc.comp z (hf.mono (inter_subset_left (t := f ⁻¹' C.chart.source)))
        (fun y hy => C.source_domain (f y) hy.2)
      exact hg.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin ht)
    rw [contMDiffWithinAt_iff_target]
    refine ⟨hcont,?_⟩
    have hmodel := (cornerModel5.contMDiff (n := k)).contMDiffAt.comp_contMDiffWithinAt z hforward
    apply hmodel.congr_of_eventuallyEq
    · filter_upwards [ht] with y hy
      change cornerModel5 (C.chart (f y))=cornerModel5 (C.forward (f y).val)
      exact congrArg cornerModel5 (C.forward_eq (f y) hy).symm
    · change cornerModel5 (C.chart (f z))=cornerModel5 (C.forward (f z).val)
      exact congrArg cornerModel5 (C.forward_eq (f z) hx).symm

theorem finiteSlab_contMDiff_iff (R : OriginalRealization U) (n m : ℕ)
    (A : FiniteMarkedSlabCornerAtlas R n m)
    {F G X : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [TopologicalSpace X] [ChartedSpace G X]
    {k : WithTop ℕ∞} (hk : k≤∞) {f : X → Slab R n m} :
    let _ := finiteSlabChartedSpace A
    ContMDiff J cornerModel5 k f ↔ ContMDiff J nativeModel k (Subtype.val ∘ f) := by
  let _ := finiteSlabChartedSpace A
  constructor
  · intro hf z
    exact (finiteSlab_contMDiffWithinAt_iff R n m A hk).mp (hf z)
  · intro hf z
    exact (finiteSlab_contMDiffWithinAt_iff R n m A hk).mpr (hf z)

end Poincare4D.ActualCutCollarDiffeomorph
