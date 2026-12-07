import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04B_Assembly_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03C_Sub1ExtAndSub2V3Reduction4D

/-! The direct conditional bridge from the three published factories to the
literal frozen V0 Sub2.5 target. The three hypotheses remain genuine. -/

set_option autoImplicit false

namespace Poincare4DModern.Core

theorem cdxUltra25_frozen_sub25_v3_of_pieces
    (hBody : Extra05ESub25_FingerShellBodies)
    (hChildA : Extra05ESub25_ChildACapFactory)
    (hChildB : Extra05ESub25_ChildBCapFactory) :
    V0Sub2_5_Stage2GropeResolution_V3 := by
  have h := extra05E_sub25_v3_of_pieces hBody hChildA hChildB
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep
  exact h η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear.1 sep

#print axioms cdxUltra25_frozen_sub25_v3_of_pieces

end Poincare4DModern.Core
