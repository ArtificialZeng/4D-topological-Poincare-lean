import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_05B_FactoryForP181S34D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03D2_Stage3ClearWithSlots4D

/-!
# Pillar 1B Direct V2 Step 3 — Unconditional Closure of Prop. 18.1 Step 3 (`k = 0`)
(`OAI_SwarmP1BDirect_Step3_Sub1DClose_05C_CloseProp181Step3Uncond4D`)

Wires compiled `UniDual_03D2_Stage3ClearWithSlots4D.p1bStep3_uniDual_03D2_stage3_clear_hits_with_slots`
into compiled `Sub1DClose_05B_FactoryForP181S34D` (built atop compiled `P181S3_02_TopDownAssembly4D`,
`P181S3_04_HandleRoomsAndNegGenPos4D`, `P181S3_03_PushDownToStage34D`, and
`UniDual_03C2B_Half2SlotsAndFPlus4D`) to close:
1. `p1bStep3_sub1D_p181s3_P2_uncond : P1BStep3P181S3_P2_HandleDualFactoryAndStage3Clear`
2. `p1bStep3_sub1D_prop181_step3_uncond : P1BStep3Prop181_Step3_Half2DualFMinusAndSeparate`
unconditionally (`k = 0`)!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

/-- Unconditional Stage-3 clearing for compiled `P1BStep3UniDualHandleSlot`, delegating directly
to compiled `p1bStep3_uniDual_03D2_stage3_clear_hits_with_slots`. -/
theorem p1bStep3_sub1D_stage3Clear_uncond : P1BStep3Sub1D_Stage3ClearWithUniDualSlots := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 k T6 dec i₁ i₂ Ω_pkg env g_C ψ_C D_oC U_modC
    C hC_fin hC_hits K_other X_forbid hK_cl hK_reg hX_fin hX_K S_use M_oth S_oth
    hSu_K hSu_C hSo_Su hSo_pw hSo_C hSo_z
  obtain ⟨C', S_oth', O_X, hα, hSub, hDisjS3, hDisjOth, hFin', hObs', hRng', hKint, hKpt,
      hOX_o, hX_OX, hOX_pt, hOX_germ⟩ :=
    p1bStep3_uniDual_03D2_stage3_clear_hits_with_slots (env := env) C hC_fin hC_hits
      hK_cl hK_reg hX_fin hX_K S_use S_oth hSu_K hSu_C hSo_Su hSo_pw hSo_C hSo_z
  refine ⟨C', S_oth', O_X, fun j => ?_, hSub, hDisjS3, hDisjOth, hFin', hObs', hRng',
    hKint, hKpt, hOX_o, hX_OX, hOX_pt, hOX_germ⟩
  simp only [P1BStep3UniDualHandleSlot.zCenter, hα j]

/-- **Unconditional Closure of `P1BStep3P181S3_P2_HandleDualFactoryAndStage3Clear`**. -/
theorem p1bStep3_sub1D_p181s3_P2_uncond : P1BStep3P181S3_P2_HandleDualFactoryAndStage3Clear :=
  p1bStep3_sub1D_p181s3_P2_of_stage3Clear p1bStep3_sub1D_stage3Clear_uncond

/-- **UNCONDITIONAL CLOSURE OF PROP. 18.1 STEP 3 (`k = 0`)**:
`P1BStep3Prop181_Step3_Half2DualFMinusAndSeparate`, depending strictly on `[propext, Classical.choice, Quot.sound]`. -/
theorem p1bStep3_sub1D_prop181_step3_uncond : P1BStep3Prop181_Step3_Half2DualFMinusAndSeparate :=
  p1bStep3_sub1D_prop181_step3_of_stage3Clear p1bStep3_sub1D_stage3Clear_uncond

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_sub1D_stage3Clear_uncond
#print axioms Poincare4DModern.Core.p1bStep3_sub1D_p181s3_P2_uncond
#print axioms Poincare4DModern.Core.p1bStep3_sub1D_prop181_step3_uncond
