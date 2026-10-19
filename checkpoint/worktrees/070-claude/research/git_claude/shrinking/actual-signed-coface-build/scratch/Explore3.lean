import ActualSignedCoface
import Poincare4D.Freedman.Casson.FiniteCancellation.ActualFiniteMarkedPair
open Poincare4D
variable (s : Bool)
example : CassonDesignRealization.ArbitraryFinite.Filled (fun _ : Fin 1 => s) = FiniteSingleCancellation.Filled (fun _ : Fin 1 => s) := rfl
example : (CassonDesignRealization.ArbitraryFinite.outerIn (fun _ : Fin 1 => s) : _ → _) = CassonFiniteStandardPair.correctedInclusion (fun _ : Fin 1 => s) := rfl
#print CassonDesignRealization.ArbitraryFinite.outerIn
#check @GeneratorFilledRadiusChange.finiteToSmallFilled
#check @ReferenceCancellation.bidiskBall
#print ReferenceCancellation.bidiskBall
#check @CassonFiniteStandardPair.markedBall
#check @CassonFiniteStandardPair.tubeInBall
#check @StandardKirbyReference.sphereHomeomorph
#check @CassonTorusPair.exists_actual_torus_standardization
