import CompressionSphere
import CanonicalCellSphere
import CellSphereTangent
import ManifoldRelativeTarget

noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff
namespace Poincare4D.ActualCompressionHemisphereRankSpec

/-- Smoothness of the unchanged original height and cap-coordinate functions in
 the genuine transported canonical sphere atlas, without any cap restriction. -/
def compressionCoordinatesSmoothTarget : Prop :=
  ContMDiff 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) 𝓘(ℝ,ℝ) ∞
    CompressionSphere.sh ∧
  ContMDiff 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) ManifoldRelativeImmersion.IPlane ∞
    CompressionSphere.sxy ∧
  ContMDiff 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) ManifoldRelativeImmersion.IPlane ∞
    CompressionSphere.capCoord

/-- Native derivative of the ORIGINAL `(2/√3) • sxy` has rank two precisely
 on the requested non-equatorial hemispheres. No global injectivity asserted. -/
def compressionHemisphereRankTarget : Prop :=
  ∀ p : DifferentialGeometry.Topology.CellBoundary 3,
    CompressionSphere.sh p ≠ 0 →
    Function.Injective (mfderiv 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2)
      ManifoldRelativeImmersion.IPlane CompressionSphere.capCoord p)

end Poincare4D.ActualCompressionHemisphereRankSpec
