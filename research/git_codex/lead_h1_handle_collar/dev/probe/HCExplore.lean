import H1HandleTargetR21
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff
#check exists_open_between_and_isCompact_closure
#check isCompact_iUnion
#check isClosed_le
#check continuous_apply
#check continuous_pi
#check EuclideanSpace.proj
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
#check ModelWithCorners.locallyCompactSpace
#check ChartedSpace.locallyCompactSpace
#synth T2Space (W U)
example : LocallyCompactSpace (W U) := by
  letI := nativeModel.locallyCompactSpace
  exact ChartedSpace.locallyCompactSpace _ (W U)
example [LocallyCompactSpace (W U)] : RegularSpace (W U) := inferInstance
#check contMDiff_fst
#check contMDiff_snd
end Poincare4D.H1.Handle
