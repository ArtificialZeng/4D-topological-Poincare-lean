import TriadPresentation
import Mathlib.Geometry.Manifold.Instances.Icc
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeVanishing
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open Poincare4D DifferentialGeometry.Topology
#check boundary_product
#check IsManifold.boundary_product
#check contMDiffOn_chart
#check contMDiffOn_chart_symm
#check OpenPartialHomeomorph.prod
#check ContMDiffOn.prodMap
#check LinearEquiv.ofSubsingleton
#check integralRelative_exact_absolute
#check integralRelative_exact_relative
#check integralRelative_exact_subspace
#check Function.Exact
#check integralSingularHomologyMap_homotopic
#check integralSingularHomologyMap_comp
#check ContMDiff.prodMk
#check contMDiff_iff_comp_subtypeVal_Icc
#print ContinuousMap.Homotopy
