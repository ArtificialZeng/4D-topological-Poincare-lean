import HLFGlue

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap Classical
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- S1-F, with both analytic suppliers discharged for the frozen NeatFrontier. -/
theorem ha_levelFieldTarget_holds : ha_levelFieldTarget U :=
  ha_glueLevelFieldTarget_holds ha_localLevelFieldTarget_holds

/-- Supplier 1 of H1: the compact level collars, using the frozen downstream flow proof. -/
theorem hcCompactLevelCollarsTarget_holds : hcCompactLevelCollarsTarget U :=
  hcCompactLevelCollarsTarget_of_levelField ha_levelFieldTarget_holds
end Poincare4D.H1.Handle
