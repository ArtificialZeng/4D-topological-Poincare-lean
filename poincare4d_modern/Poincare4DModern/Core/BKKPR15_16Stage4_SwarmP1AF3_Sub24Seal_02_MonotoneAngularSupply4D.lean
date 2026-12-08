/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_03B_CloseHP1A_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_01_UncondSlot1Closure4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_01_EndgameRootAdapters4D

/-!
# Frontier #3 Path Alpha Half-1 Seal: Unconditional `SwRootWireSub24MonotoneAngularSupply` (`k = 0`)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_02_MonotoneAngularSupply4D`)

Closes Path Alpha Half 1 (`SwRootWireSub24MonotoneAngularSupply`) UNCONDITIONALLY (`k = 0`) via
TWO independent compiled Slot-1 closures (`Sub24Prot_03B` AND `Sub24Seal_01`), reducing untouched
frozen `Poincare4DModern.Core.hP1A_v3` to the SINGLE remaining Path Alpha hypothesis
`SwRootWireSub25ClosedLocHalfwayAngularReserve` (ZERO Slot 1 `Sub2.4`, ZERO all-Case-A restriction)!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

/-- **Path Alpha Half 1 (`sub24Seal_monotoneAngularSupply_uncond : SwRootWireSub24MonotoneAngularSupply`)**:
Combines `Sub24Prot_03B.sub24Prot_exists_monotone_S1_and_sep_avoiding` with
`CdxUltra25B_77.cdxUltra25B_angularReserveUnion_admissible` unconditionally (`k = 0`). -/
theorem sub24Seal_monotoneAngularSupply_uncond :
    SwRootWireSub24MonotoneAngularSupply := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨hRcl, hRw, hRc⟩ := cdxUltra25B_angularReserveUnion_admissible Qv hLift hEx.toFull
  exact sub24Prot_exists_monotone_S1_and_sep_avoiding η_fill Qv hLift hEx
    (cdxUltra25B_angularReserveUnion Qv) hRcl hRw hRc

/-- **Independent Second Route (`sub24Seal_monotoneAngularSupply_route2_uncond : SwRootWireSub24MonotoneAngularSupply`)**:
Closes `SwRootWireSub24MonotoneAngularSupply` via `Sub24Seal_01` (`Cdx24P2_71/73/75/77/79/80/83` +
`Sub24_06D1/06C2` + `Sub24Trim_02D` + `Sub24Prot_02C1`), independent of `Sub24_06D2/06D3` and `Sub24Prot_03A/03B`. -/
theorem sub24Seal_monotoneAngularSupply_route2_uncond :
    SwRootWireSub24MonotoneAngularSupply :=
  fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hEx =>
    sub24Seal_exists_monotone_angular_supply η_fill Qv hLift hEx

/-- **Path Alpha 1-Slot Reduction to Untouched Frozen `Poincare4DModern.Core.hP1A_v3` (Route 1)**:
`SwRootWireSub25ClosedLocHalfwayAngularReserve → Poincare4DModern.Core.hP1A_v3`! -/
theorem sub24Seal_hP1A_v3_of_halfwayAngularSub25
    (h25 : SwRootWireSub25ClosedLocHalfwayAngularReserve) :
    Poincare4DModern.Core.hP1A_v3 :=
  swRootWire_hP1A_v3_of_monotoneAngularSupply_and_halfwaySub25
    sub24Seal_monotoneAngularSupply_uncond h25

/-- **Path Alpha 1-Slot Reduction to Untouched Frozen `Poincare4DModern.Core.hP1A_v3` (Independent Route 2)**:
`SwRootWireSub25ClosedLocHalfwayAngularReserve → Poincare4DModern.Core.hP1A_v3` via `Sub24Seal_01`! -/
theorem sub24Seal_hP1A_v3_of_halfwayAngularSub25_route2
    (h25 : SwRootWireSub25ClosedLocHalfwayAngularReserve) :
    Poincare4DModern.Core.hP1A_v3 :=
  swRootWire_hP1A_v3_of_monotoneAngularSupply_and_halfwaySub25
    sub24Seal_monotoneAngularSupply_route2_uncond h25

#print axioms sub24Seal_monotoneAngularSupply_uncond
#print axioms sub24Seal_monotoneAngularSupply_route2_uncond
#print axioms sub24Seal_hP1A_v3_of_halfwayAngularSub25
#print axioms sub24Seal_hP1A_v3_of_halfwayAngularSub25_route2

end Poincare4DModern.Core
