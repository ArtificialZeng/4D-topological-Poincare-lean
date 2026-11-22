import R3CB4PlanarArc
import DifferentialGeometry.Topology.FundamentalGroup.Sphere
open Set Metric Topology
open DifferentialGeometry.Topology
open Poincare4D.Thm51Rows34
#check simplyConnectedSpace_sphere_of_orthogonal_rank_gt_one
#check simplyConnectedSpace_cellBoundaryThree
#check SphereTwo
#check sphereTwo_source_simplyConnected
#check Homeomorph.toHomotopyEquiv
#check OpenPartialHomeomorph.continuousOn_symm
#check OpenPartialHomeomorph.symm_apply_apply
#check OpenPartialHomeomorph.apply_symm_apply
#check Path.Homotopic.cast
#check Path.map_coe
#check Path.cast
#check Metric.infinite_sphere
#check Infinite.of_injective
#check ContinuousOn.mono
#synth Infinite (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
#synth SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
