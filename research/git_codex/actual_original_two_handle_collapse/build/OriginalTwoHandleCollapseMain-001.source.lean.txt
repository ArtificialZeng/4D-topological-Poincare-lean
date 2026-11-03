import ActualCarrierCollapse

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalTwoHandleCollapse
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperMorseHandleCharts ProperMorseHandleAttachment
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

theorem actual_chart_collapse : actualChartCollapseTarget := by
  intro H X _ _ _ _ I g c D hg
  exact chartCollapseProperty_holds D hg

theorem actual_original_two_handle_collapse : originalTwoHandleCollapseTarget := by
  intro P _ _ _ _ U g hg c D
  exact chartCollapseProperty_holds D hg.continuous

theorem actual_chart_collapse_literal :
    ∀ (H X : Type) [TopologicalSpace H] [TopologicalSpace X] [T2Space X]
      [ChartedSpace H X] (I : ModelWithCorners ℝ (MorseModel 5) H)
      (g : X → ℝ) (c : ℝ) (D : MorseChart 5 2 (by decide) c I g) (hg : Continuous g),
      chartCollapseProperty D hg := actual_chart_collapse

theorem actual_original_two_handle_collapse_literal :
    ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
      [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
      (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
      (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
      (c : ℝ) (D : MorseChart 5 2 (by decide) c fiveModel g),
      chartCollapseProperty D hg.continuous := actual_original_two_handle_collapse

end Poincare4D.ActualOriginalTwoHandleCollapse
