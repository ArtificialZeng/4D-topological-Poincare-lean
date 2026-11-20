import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeComparison
import DifferentialGeometry.Topology.Homology.Relative.SingularExcision

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set

universe u

namespace TestBridge
open DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

lemma chains_eq (A : Set X) :
    integralRelativeChains A =
      (SingularPair.pair (TopCat.of X) A).chainComplex SingularPair.integerCoefficients := by
  rfl

#check @chains_eq

end TestBridge
