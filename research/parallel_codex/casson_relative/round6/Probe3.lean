import FiniteCapSeamConsumer
import Mathlib.Geometry.Manifold.Instances.Sphere
open Set Metric Topology
open scoped Manifold
#check Topology.IsEmbedding.of_comp
#check Topology.IsInducing.of_comp
#check Topology.IsEmbedding.isOpenEmbedding
#check Topology.IsEmbedding.isOpenEmbedding_of_isOpen_range
#check Topology.IsOpenEmbedding.toOpenPartialHomeomorph
#check IsOpenEmbedding.toOpenPartialHomeomorph
#check OpenPartialHomeomorph.subtypeRestr
#check OpenPartialHomeomorph.ofSet
#check OpenPartialHomeomorph.trans
#check IsOpenEmbedding.of_isEmbedding_isOpenMap
#check WithLp.toLp
#check WithLp.ofLp_injective
#check EuclideanSpace.equiv
#check EuclideanSpace.proj
#check ContinuousLinearEquiv.piCongrRight
#synth ChartedSpace (EuclideanSpace ℝ (Fin 3)) (sphere (0:Poincare4D.StandardKirbyReference.E4) 1)
#check isEmbedding_subtype_val
#check Subtype.val_injective
