import OriginalHandleBoundaryCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace CategoryTheory
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalHandleBoundary
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment DifferentialGeometry.Topology.Handle
open ProperCobordism ProperMorseHandleCharts ProperMorseHandleAttachment
open ActualSphereHomologyOutwardComparison ActualWhitneyMeetingEndpointSignComparison CleanSphereArcs
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

theorem actual_source_disk_generator : coreFundamentalClassTarget := coreFundamentalClassTarget_holds

theorem actual_source_disk_generator_literal :
  ∃ a : integralRelativeHomology 3 coreBoundary,
    Bijective (fun k : ℤ=>k • a) ∧ integralRelativeConnecting 2 coreBoundary a=coreBoundaryClass := coreFundamentalClassTarget_holds

theorem actual_original_handle_boundary : originalHandleBoundaryTarget := originalHandleBoundaryTarget_holds

theorem actual_original_handle_boundary_literal :
  ∃ a : integralRelativeHomology 3 coreBoundary,
    Bijective (fun k : ℤ=>k • a) ∧ integralRelativeConnecting 2 coreBoundary a=coreBoundaryClass ∧
    ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
      [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
      (U : Opens P) (g : CappedCylinder (U:Set P) → ℝ)
      (_hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g) (c : ℝ)
      (D : MorseChart 5 3 (by decide) c fiveModel g) (A : Set (CappedCylinder (U:Set P))),
      A⊆coreLower D →
      actualTripleBoundary D A (actualCoreClass D a)=
        integralAbsoluteToRelative 2 (Subtype.val ⁻¹' A : Set (coreLower D))
          (integralSingularHomologyMap 2 (actualAttaching D) integralCanonicalSphereClass) := originalHandleBoundaryTarget_holds

end Poincare4D.ActualOriginalHandleBoundary
