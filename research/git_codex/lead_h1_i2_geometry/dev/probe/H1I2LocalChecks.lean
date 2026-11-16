import H1I2EndpointCollars
import HLFMain
import Mathlib.Topology.Connected.LocallyPathConnected
open Set Function Topology Filter TopologicalSpace
open scoped Manifold ContDiff
#check ContinuousOn.comp_continuous
#check IsPathConnected.image
#check IsOpen.isOpenMap_subtype_val
#check IsOpen.locallyPathConnectedSpace
#check max_lt_iff
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
example : LocallyPathConnectedSpace (W U) := by infer_instance
end Poincare4D.H1.Handle.H1I2
