import HTPFlow
import HTP2Center
import HTP2Radial
import HTAShrink
import HTAAdapt
import HLFMain
import HA4Tube
import HTEquivalence
import HCCollar

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- HA0a from the accepted compact-level collar supplier. -/
theorem handleCollarTarget_holds : handleCollarTarget U :=
  handleCollarTarget_holds_of_compactLevelCollars hcCompactLevelCollarsTarget_holds

/-- The accepted five analytic parts supply the frozen one-core tubular target. -/
theorem ht_oneCoreTubularTarget_holds : ht_oneCoreTubularTarget U :=
  ht_oneCoreTubularTarget_of_parts ha_flowRegularityTarget_holds ha_centerChartTarget_holds
    ha_radialFieldTarget_holds ha_shrinkTubeTarget_holds ha_adaptTubeTarget_holds

/-- HA0b from the accepted one-core equivalence. The older name is owned by HTMain. -/
theorem handleTubularTarget_holds_unconditional : handleTubularTarget U :=
  handleTubularTarget_iff_oneCore.mpr ht_oneCoreTubularTarget_holds

#print axioms handleCollarTarget_holds
#print axioms ht_oneCoreTubularTarget_holds
#print axioms handleTubularTarget_holds_unconditional

end Poincare4D.H1.Handle
