import FixedSheetFiniteCoverCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFixedSheetFiniteCover
open ManifoldRelativeImmersion ManifoldRelativeCompletion
open ActualFixedSheetTransverseStep CoreReembedding.WhitneyGeneralPosition
open DifferentialGeometry.Topology

theorem original_fixed_sheet_finite_cover :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (g : CellBoundary 3 → X),
    ContMDiff IPlane JFour ∞ d → ContMDiff SphereModel JFour ∞ g →
    ∀ (C U : Set ℂ), IsCompact C → IsOpen U →
    (∀ q ∈ originalMixedCoincidences d g C,
      q.1 ∈ U ∧ JFour.IsInteriorPoint (d q.1)) →
    ∃ (n : ℕ) (center : Fin n → MixedSpace)
      (data : ∀ i, FixedSheetCoverData d g U (center i)),
      (∀ i, center i ∈ originalMixedCoincidences d g C) ∧
      originalMixedCoincidences d g C ⊆ ⋃ i, interior (data i).pairCore ∧
      IsCompact (mixedResidual C (fun i => (data i).pairCore)) ∧
      (∀ q ∈ mixedResidual C (fun i => (data i).pairCore), d q.1 ≠ g q.2) ∧
      NativeMixedSurjectiveOn d g (mixedResidual C (fun i => (data i).pairCore)) :=
  fixedSheetFiniteCoverTarget_holds

/-- The exact buffered hypotheses consumed by the fixed-sheet Sard step,
for any CURRENT disk map satisfying the future-chart constraint. -/
theorem FixedSheetCoverData.current_buffer_hypotheses
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {d : ℂ → X} {g : CellBoundary 3 → X} {U : Set ℂ} {p : MixedSpace}
    (D : FixedSheetCoverData d g U p) (current : ℂ → X)
    (hcurrent : MapsTo current D.sourceBuffer D.chart.source) :
    (∀ q ∈ D.pairBuffer, current q.1 ∈ D.chart.source ∧ g q.2 ∈ D.chart.source) ∧
    (∀ q ∈ D.pairBuffer, D.bump q.1 = 1) ∧
    D.pairCore ⊆ D.pairBuffer ∩ D.pairChart.source ∧
    tsupport D.bump ⊆ U ∩ current ⁻¹' D.chart.source := by
  refine ⟨?_,?_,?_,?_⟩
  · intro q hq
    exact ⟨hcurrent (D.fst_buffer (subset_closure hq)),D.snd_chart_safe q (subset_closure hq)⟩
  · intro q hq
    exact D.left_one q (subset_closure hq)
  · intro q hq
    exact ⟨D.core_subset_buffer hq,D.pair_chart_safe (subset_closure (D.core_subset_buffer hq))⟩
  · intro z hz
    exact ⟨D.support_permitted hz,hcurrent (D.support_subset_source hz)⟩

#print axioms original_fixed_sheet_finite_cover
#print axioms FixedSheetCoverData.current_buffer_hypotheses
end Poincare4D.ActualFixedSheetFiniteCover
