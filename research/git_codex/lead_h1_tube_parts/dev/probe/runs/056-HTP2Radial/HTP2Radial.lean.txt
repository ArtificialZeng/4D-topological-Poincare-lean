import HTP2RadialGlue
import HTP2RadialInterior
import HTP2RadialHalf
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- T2b, the exact frozen radial field supplier. -/
theorem ha_radialFieldTarget_holds : ha_radialFieldTarget U := by
  intro X N S G hG hSG
  apply htp2_radialField_of_local S _ G hG hSG
  cases hp : S.placement with
  | interior => exact htp2_radial_interior S hp
  | half s => exact htp2_radial_half S s hp
  | mixed s => exact (S.placement_ne_mixed s hp).elim
end Poincare4D.H1.Handle
