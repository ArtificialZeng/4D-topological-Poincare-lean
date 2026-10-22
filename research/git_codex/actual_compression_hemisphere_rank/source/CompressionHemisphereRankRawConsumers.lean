import CompressionHemisphereRankMain

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace InnerProductSpace
namespace Poincare4D.ActualCompressionHemisphereRank
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts CanonicalSphereArcNormal
open ActualCompressionHemisphereRankSpec ManifoldRelativeImmersion

/-- Literal expanded global smoothness target on the original coordinates. -/
theorem exact_raw_compression_coordinates_smooth :
  ContMDiff 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) 𝓘(ℝ,ℝ) ∞
    CompressionSphere.sh ∧
  ContMDiff 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) ManifoldRelativeImmersion.IPlane ∞
    CompressionSphere.sxy ∧
  ContMDiff 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) ManifoldRelativeImmersion.IPlane ∞
    CompressionSphere.capCoord :=
  compressionCoordinatesSmoothTarget_holds

/-- Literal expanded rank target, with original capCoord and ONLY nonzero height. -/
theorem exact_raw_compression_hemisphere_rank :
  ∀ p : DifferentialGeometry.Topology.CellBoundary 3,
    CompressionSphere.sh p ≠ 0 →
    Function.Injective (mfderiv 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2)
      ManifoldRelativeImmersion.IPlane CompressionSphere.capCoord p) :=
  compressionHemisphereRankTarget_holds

/-- The simultaneous author's closed cap region uses precisely this condition.
No profiles, seams, ambient collar or whole-sphere immersion are constructed here. -/
theorem exact_raw_closed_cap_region_rank :
    ∀ (p : DifferentialGeometry.Topology.CellBoundary 3) (b : ℝ),
      0<b → b≤|CompressionSphere.sh p| →
      Function.Injective (mfderiv 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2)
        ManifoldRelativeImmersion.IPlane CompressionSphere.capCoord p) :=
  original_closed_cap_region_derivative_injective

end Poincare4D.ActualCompressionHemisphereRank
#print axioms Poincare4D.ActualCompressionHemisphereRank.exact_raw_compression_coordinates_smooth
#print axioms Poincare4D.ActualCompressionHemisphereRank.exact_raw_compression_hemisphere_rank
