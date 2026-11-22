import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeComparison
import DifferentialGeometry.Topology.Homology.Relative.SingularExcision

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set

universe u

namespace TestBridge2
open DifferentialGeometry.Topology

#print SSetPair.chainComplex
#check @SSetPair.isColimitCokernelCofork
#check @SSetPair.chainComplexπ
#check @SSetPair.chainComplexMap_right_chainComplexπ

end TestBridge2
