import H1I2Reduction
import H1I2CoreTransfer
import H1I2GraphStatements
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

/-- The trace and handle-result part of the frozen transfer leaf is discharged. -/
theorem componentTransferLeaf_of_graphReplacement
    (hG : GraphReplacementLeaf U) : ComponentTransferLeaf U := by
  intro n X N hX j A S hdisj hreal hgraph O Res
  exact invUpTo_two_core_to_tail n S O Res (hG n X N hX j A S hdisj hreal hgraph)

/-- I2 now depends on endpoint smoothing, controlled network selection,
and a purely component-theoretic replacement of path images by cores. -/
theorem i2GeometryW_of_arc_network_graph (R : OriginalRealization U)
    (hArc : ArcSiteLeaf U) (hNetwork : NetworkLeaf R)
    (hGraph : GraphReplacementLeaf U) : i2GeometryW R :=
  i2GeometryW_of_leaves R hArc hNetwork
    (componentTransferLeaf_of_graphReplacement hGraph)
end Poincare4D.H1.Handle.H1I2
