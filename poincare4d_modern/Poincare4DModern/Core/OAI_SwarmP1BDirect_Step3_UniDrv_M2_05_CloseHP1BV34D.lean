import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_M2_04D2_ClosePiece2Rich4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_35_CloseRichStep1_4D

/-!
# Pillar 1B Direct V2 Step 3 — `UniDrv_M2_05`:
# Unconditional Closure of Prop. 18.1 Step 1 and Frozen **`Poincare4DModern.Core.hP1B_v3`**
(`OAI_SwarmP1BDirect_Step3_UniDrv_M2_05_CloseHP1BV34D`)

Wires the three unconditionally closed rich Step-1 pieces into
`P181S3_S1_01.p1bStep3_p181s3_step1_of_rich_pieces` and
`P181S3_S1_01.p1bStep3_p181s3_hP1B_v3_of_rich_pieces`:
- `P1_rich`: `CdxS1_35.cdxS1_piece1Rich_uncond : P1BStep3P181S3_S1_Piece1Rich`
- `P3_pre_rich`: `CdxS1_13.cdxS1_clearSrawRich_uncond : P1BStep3P181S3_S1_ClearSrawRich`
- `P2_rich`: our own `M2_04D2.p1bStep3_uniDrv_piece2Rich_uncond : P1BStep3P181S3_S1_Piece2Rich`
  (driven by our compiled `M2_04A` → `M2_04B` → `M2_04C1` → `M2_04C2` → `M2_04D1A` → `M2_04D1B` → `M2_04D2`
  height-4 multi-patch tubing pipeline)

Unconditionally exports:
- **`Poincare4DModern.Core.p1bStep3_uniDrv_step1_uncond : P1BStep3Prop181_Step1_Half1Height2AndR6Minus`**
- **`Poincare4DModern.Core.p1bStep3_uniDrv_hP1B_v3_uncond : Poincare4DModern.Core.hP1B_v3`**

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

/-- **Unconditional Closure of Prop. 18.1 Step 1 (`p1bStep3_uniDrv_step1_uncond`)**
via `p1bStep3_p181s3_step1_of_rich_pieces` + our own `p1bStep3_uniDrv_piece2Rich_uncond`. -/
theorem p1bStep3_uniDrv_step1_uncond : P1BStep3Prop181_Step1_Half1Height2AndR6Minus :=
  p1bStep3_p181s3_step1_of_rich_pieces
    cdxS1_piece1Rich_uncond
    cdxS1_clearSrawRich_uncond
    p1bStep3_uniDrv_piece2Rich_uncond

/-- **UNCONDITIONAL CLOSURE OF FROZEN `Poincare4DModern.Core.hP1B_v3`
(`p1bStep3_uniDrv_hP1B_v3_uncond`)** via `p1bStep3_p181s3_hP1B_v3_of_rich_pieces` +
our own `p1bStep3_uniDrv_piece2Rich_uncond`! -/
theorem p1bStep3_uniDrv_hP1B_v3_uncond : Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_p181s3_hP1B_v3_of_rich_pieces
    cdxS1_piece1Rich_uncond
    cdxS1_clearSrawRich_uncond
    p1bStep3_uniDrv_piece2Rich_uncond

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_step1_uncond
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_hP1B_v3_uncond
