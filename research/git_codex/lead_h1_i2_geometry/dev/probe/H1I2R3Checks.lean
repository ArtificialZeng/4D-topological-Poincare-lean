import H1I2NetRouting
import H1I2NetFrontier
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

#check Bornology.IsBounded.subset_ball
#check IsCompact.isBounded
#check Homeomorph.isClosedEmbedding
#check Module.rank_euclideanSpace
#check Module.finrank_lt_iff_rank_lt
#check isPathConnected_iff_pathConnectedSpace
example : 1 < Module.rank ℝ Euclidean4 := by simp [Euclidean4]
end Poincare4D.H1.Handle.H1I2
