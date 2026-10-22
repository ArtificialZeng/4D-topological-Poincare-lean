import RegularLevelOrientationTarget
import DifferentialGeometry.Topology.Manifold.ProductOrientation
import DifferentialGeometry.Topology.Manifold.Interval.Tangent
import DifferentialGeometry.Topology.Manifold.SmoothOrientationPullback
import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRegularLevelOrientation
open ProperCobordism NativeComparisonTransport
open DifferentialGeometry.Topology.Manifold
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The genuine boundary interval atlas is oriented using its actual derivative. -/
def intervalSmoothOrientation : SmoothOrientation (𝓡∂ 1) unitInterval :=
  pullbackSmoothOrientation (𝓡∂ 1) 𝓘(ℝ,ℝ) Subtype.val
    contMDiff_subtypeVal_Icc
    (fun t => (DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc t).bijective)
    (euclideanSmoothOrientation ℝ (Module.finBasis ℝ ℝ).orientation)

/-- O-W uses exactly the open product atlas defining the native capped cylinder. -/
theorem actualCappedOrientationTarget_holds : actualCappedOrientationTarget := by
  intro P _ _ _ _ oP U
  obtain ⟨oI, _⟩ := exists_manifoldOrientation_eq_of_smoothOrientation
    (𝓡∂ 1) intervalSmoothOrientation
  have oI' : DifferentialGeometry.ManifoldOrientation (𝓡∂ 1) unitInterval 1 := by
    simpa using oI
  let oProd := DifferentialGeometry.productOrientation 𝓘(ℝ,Euclidean4) (𝓡∂ 1)
    (by norm_num : 1 ≤ 4) (by norm_num : 1 ≤ 1) oP oI'
  have oProd' : DifferentialGeometry.ManifoldOrientation nativeModel (P × unitInterval)
      (Module.finrank ℝ (Euclidean4 × EuclideanSpace ℝ (Fin 1))) := by
    simpa [Euclidean4] using oProd
  exact ⟨restrictSmoothOrientation nativeModel (CappedBoundary.cappedOpen U)
    (smoothOrientationOfManifoldOrientation nativeModel oProd')⟩
end Poincare4D.ActualRegularLevelOrientation
