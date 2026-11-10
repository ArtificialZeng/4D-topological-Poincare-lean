import OriginalCountableMorseDecomposition
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Relative
import DifferentialGeometry.Topology.Attachment.Union
import Lean
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff ContinuousMap
open Poincare4D DifferentialGeometry.Topology
#check ModelWithCorners.boundary
#check ModelWithCorners.prod
#check EuclideanHalfSpace
#check EuclideanHalfSpace.boundary
#check HomologicalComplex.homologyMap
#check cokernel.map
#check cokernel.map_π
#check integralSingularChainMap
#check integralSingularHomologyMap
#check AdjunctionSpace
#check adjunctionLower
#check adjunctionCell
#check ModuleCat.Hom.hom
#check ContinuousMap.comp
#check (𝓡∂ 4).prod (𝓡∂ 1)
#check Metric.mem_closedBall
#print Poincare4D.Disk
#check Homeomorph.isClosedEmbedding
