import DoublePointTarget
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualDoublePointNormalForm
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ActualImmersionSelfPairs
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
#check NativeSelfTransverse
#check LinearMap.mem_range
#check LinearMap.mem_range_self
#check ContMDiff.mdifferentiableAt
#check Homeomorph.prodComm
#check ContinuousLinearMap.toLinearMap
end Poincare4D.ActualDoublePointNormalForm
