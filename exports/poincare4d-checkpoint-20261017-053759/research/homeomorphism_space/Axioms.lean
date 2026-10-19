import Poincare4D.HomeomorphismSpace

#print axioms Poincare4D.HomeomorphismSpace.isClosed_inversePairSet
#print axioms Poincare4D.HomeomorphismSpace.instCompleteSpaceInversePair
#print axioms Poincare4D.HomeomorphismSpace.instBaireSpaceInversePair
#print axioms Poincare4D.HomeomorphismSpace.toHomeomorph
#print axioms Poincare4D.HomeomorphismSpace.ofHomeomorph
#print axioms Poincare4D.HomeomorphismSpace.toHomeomorph_ofHomeomorph
#print axioms Poincare4D.HomeomorphismSpace.ofHomeomorph_toHomeomorph
#print axioms Poincare4D.HomeomorphismSpace.homeomorphEquiv
#print axioms Poincare4D.HomeomorphismSpace.identityPair
#print axioms Poincare4D.HomeomorphismSpace.instInhabitedInversePair
#print axioms Poincare4D.HomeomorphismSpace.dist_forward_apply_le
#print axioms Poincare4D.HomeomorphismSpace.dist_inverse_apply_le
#print axioms Poincare4D.HomeomorphismSpace.continuous_forward
#print axioms Poincare4D.HomeomorphismSpace.continuous_inverse
#print axioms Poincare4D.HomeomorphismSpace.isClosed_fixedOutsideSet
#print axioms Poincare4D.HomeomorphismSpace.instCompleteSpaceSupportedInversePair
#print axioms Poincare4D.HomeomorphismSpace.instBaireSpaceSupportedInversePair
#print axioms Poincare4D.HomeomorphismSpace.instInhabitedSupportedInversePair
#print axioms Poincare4D.HomeomorphismSpace.supportedToHomeomorph
#print axioms Poincare4D.HomeomorphismSpace.supportedToHomeomorph_apply_of_notMem
#print axioms Poincare4D.HomeomorphismSpace.supportedToHomeomorph_symm_apply_of_notMem

open Poincare4D.HomeomorphismSpace

variable (X : Type*) [MetricSpace X] [CompactSpace X]

example : CompleteSpace (InversePair X) := inferInstance
example : BaireSpace (InversePair X) := inferInstance
example : Nonempty (InversePair X) := inferInstance
example (K : Set X) : CompleteSpace (SupportedInversePair K) := inferInstance
example (K : Set X) : BaireSpace (SupportedInversePair K) := inferInstance
example (K : Set X) : Nonempty (SupportedInversePair K) := inferInstance
