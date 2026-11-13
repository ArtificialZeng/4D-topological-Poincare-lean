import HTP2CenterInterior
import HTP2CenterHalf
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
/-- T2a, the exact frozen centre chart supplier. -/
theorem ha_centerChartTarget_holds : ha_centerChartTarget U := by
  intro X N S G hG hSG
  cases hp : S.placement with
  | interior => exact htp2_center_interior S hp G hG hSG
  | half s => exact htp2_center_half S s hp G hG hSG
  | mixed s => exact (S.placement_ne_mixed s hp).elim
end Poincare4D.H1.Handle
