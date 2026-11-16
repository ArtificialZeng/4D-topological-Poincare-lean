import H1I2Statements
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

#print OriginalCountableMorseDecomposition.OriginalRealization
#check IsProperMap.isCompact_preimage
#check IsCompact.preimage
#check isCompact_iUnion
#check H1I1.component_clopen
#check H1I1.finite_compact_components
#check ActualClosedTailCompactRegion.isCompact_closure_retained_compl
end Poincare4D.H1.Handle.H1I2
