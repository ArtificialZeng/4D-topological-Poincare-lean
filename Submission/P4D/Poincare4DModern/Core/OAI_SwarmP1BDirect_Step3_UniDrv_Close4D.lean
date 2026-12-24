import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_02_Unified3PassDriver4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2B_BdyTwistV2_P3A_01_UnifiedDriver4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Unconditional `P1BStep3Unified3PassDriver` Export
(`OAI_SwarmP1BDirect_Step3_UniDrv_Close4D`)

Exports unconditional closure of `P1BStep3Unified3PassDriver` (verifying both the 3-pass
`2 → 6 → 14 → 42 ≤ 47` hop driver and the single-pass `6 ≤ 47` hop driver), together with
the direct single-hypothesis reductions of literal `P1B-3A`, `P1BDirectV2Step3`, and frozen
`Poincare4DModern.Core.hP1B_v3` to `P1BStep3ClearCapOffSideCapEngine` alone.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

/-- **Unconditional Closure of `P1BStep3Unified3PassDriver`** (3-pass countable locally-finite
enumeration `2 → 6 → 14 → 42 ≤ 47` hops). -/
theorem p1bStep3_uniDrv_unified3PassDriver_uncond : P1BStep3Unified3PassDriver :=
  p1bStep3_unified_3pass_driver_uncond

/-- **Sharp 6-Hop Closure of `P1BStep3Unified3PassDriver`** (`m_rad = 6 ≤ 47` hops). -/
theorem p1bStep3_uniDrv_unified3PassDriver_6hop_uncond : P1BStep3Unified3PassDriver :=
  p1bStep3V2_unified3PassDriver_uncond

/-- **Single-Engine Reduction of Literal `hP1B_3A`** (`P1BDirectV2Step3Sub1_PrecontractAndSeparate True True`). -/
theorem p1bStep3_uniDrv_step3Sub1_of_engine (hEng : P1BStep3ClearCapOffSideCapEngine) :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) :=
  p1bStep3_unified_step3Sub1_of_engine_and_driver hEng p1bStep3_uniDrv_unified3PassDriver_uncond

/-- **Single-Engine Reduction of ALL of `P1BDirectV2Step3`**. -/
theorem p1bStep3_uniDrv_step3_of_engine (hEng : P1BStep3ClearCapOffSideCapEngine) :
    P1BDirectV2Step3 :=
  p1bStep3_unified_step3_of_engine_and_driver hEng p1bStep3_uniDrv_unified3PassDriver_uncond

/-- **Single-Engine Reduction of Frozen `Poincare4DModern.Core.hP1B_v3`**. -/
theorem p1bStep3_uniDrv_hP1B_v3_of_engine (hEng : P1BStep3ClearCapOffSideCapEngine) :
    Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_unified_hP1B_v3_of_engine_and_driver hEng p1bStep3_uniDrv_unified3PassDriver_uncond

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_unified3PassDriver_uncond
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_unified3PassDriver_6hop_uncond
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_step3Sub1_of_engine
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_step3_of_engine
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_hP1B_v3_of_engine
