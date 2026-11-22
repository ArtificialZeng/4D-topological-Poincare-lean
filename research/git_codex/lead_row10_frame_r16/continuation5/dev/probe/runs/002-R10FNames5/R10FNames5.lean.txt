import R10FAudit4
import DifferentialGeometry.Topology.InvarianceOfDomainManifold
import Mathlib.Topology.Compactification.OnePoint.Sphere

noncomputable section
open Set Metric Topology Filter
open scoped OnePoint Manifold ContDiff
#check DifferentialGeometry.Topology.invariance_of_domain_isOpen_image_of_finrank_eq
#check OnePoint.map
#check OnePoint.continuous_map
#check OnePoint.continuous_iff
#check OnePoint.continuous_iff_from
#check onePointEquivSphereOfFinrankEq
#check Homeomorph.onePointCongr
#check IsProperMap.restrict
#check IsProperMap.restrictPreimage
#check IsOpenEmbedding.isOpen_iff_image_isOpen
#check Metric.isOpen_ball
#check Homeomorph.unitBall
#check OpenPartialHomeomorph.unitBall
#check OpenPartialHomeomorph.univBall
#check EuclideanSpace.equiv
#check ContinuousLinearEquiv.ofFinrankEq
#check Continuous.isClosedEmbedding
#check IsCompact.of_isClosed_subset
#check OnePoint.isOpenEmbedding_coe
#check Homeomorph.setCongr
#check Homeomorph.image
#check Metric.sphere
#check Metric.sphere.instChartedSpace
#check Metric.sphereChartedSpace
#check EuclideanSpace.instNormedSpace
example (r : ℝ) [Fact (0 < r)] :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Metric.sphere (0 : ℂ) r) := inferInstance
example (r : ℝ) [Fact (0 < r)] :
    ChartedSpace (EuclideanSpace ℝ (Fin 1) × ℂ) (Metric.sphere (0 : ℂ) r × ℂ) := inferInstance
