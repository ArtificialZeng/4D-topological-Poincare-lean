import TwoCoreRelativeReadCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalTwoCoreRelativeRead
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperMorseHandleCharts ProperMorseHandleAttachment
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

theorem actual_source_core_relative_read : sourceCoreRelativeReadIsoTarget := by
  intro H X _ _ _ _ I g c D hg
  exact sourceCoreRelativeRead_bijective D hg

theorem actual_original_source_core_relative_read : originalSourceCoreRelativeReadIsoTarget := by
  intro P _ _ _ _ U g hg c D
  exact sourceCoreRelativeRead_bijective D hg.continuous

theorem actual_source_core_relative_read_literal :
    ∀ (H X : Type) [TopologicalSpace H] [TopologicalSpace X] [T2Space X]
      [ChartedSpace H X] (I : ModelWithCorners ℝ (MorseModel 5) H)
      (g : X → ℝ) (c : ℝ) (D : MorseChart 5 2 (by decide) c I g) (hg : Continuous g),
      Bijective (sourceCoreRelativeRead D hg) := actual_source_core_relative_read

theorem actual_original_source_core_relative_read_literal :
    ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
      [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
      (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
      (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
      (c : ℝ) (D : MorseChart 5 2 (by decide) c fiveModel g),
      Bijective (sourceCoreRelativeRead D hg.continuous) := actual_original_source_core_relative_read

end Poincare4D.ActualOriginalTwoCoreRelativeRead
