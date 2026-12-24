/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_ChainDAGToHP1Av34D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step0Uncond4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1Uncond4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step2Uncond4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step3Uncond4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true

noncomputable section

namespace Poincare4DModern.Core

/-- Unconditional closure of `hP1A_v3` via the 4-step static-envelope DAG (`SwFinal_99B`). -/
theorem swFinal99B_hP1A_v3_uncond : Poincare4DModern.Core.hP1A_v3 :=
  swFinal99B_hP1A_v3_of_staticEnv_4step_DAG
    swFinal99B_step0_uncond swFinal99B_step1_uncond swFinal99B_step2_uncond swFinal99B_step3_uncond

#print axioms Poincare4DModern.Core.swFinal99B_hP1A_v3_uncond

end Poincare4DModern.Core
