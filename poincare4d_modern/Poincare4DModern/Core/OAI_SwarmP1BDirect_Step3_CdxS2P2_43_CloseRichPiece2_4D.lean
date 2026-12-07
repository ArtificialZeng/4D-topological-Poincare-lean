import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_55_CloseRichPiece2_4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_73_HPPushedTube4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_28_ScaledInnerFamilyGlue4D

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
noncomputable section
namespace Poincare4DModern.Core

/-- Literal, non-vacuous rich Piece 2. The handle-preparation,
buffer-protected global surgery, exact inner-cap gluing and final
height-four tubing are all independently compiled constructions. -/
theorem cdxS2P2_step1_piece2Rich_uncond : P1BStep3P181S3_S1_Piece2Rich := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0 P0 P1 S_clean hSfor hScap hSA1 hSD hSmix
  obtain ⟨HP⟩ := m2_04d1a_build_handlePrep hCol P1 S_clean hSA1 hSD hSmix
  obtain ⟨G⟩ := cdxUltra3A_pushedBufferedData P1 S_clean HP hCol hSfor hScap hSmix
  exact cdxUltra3A_HP_pushed_tube P1 S_clean HP hCol hSfor hSA1 hSmix
    G.b G.bᵢ G.C G.I G.J G.η G.τ G.s G.κ G.hη G.hτ G.hs G.hκ G.hCi G.hCpw
    G.hAnn G.hCBdy G.hCP G.hCS G.hCmix G.hInit G.hJi G.hJpw G.hJAnn G.hJKeep
    G.hJP G.hJS G.hJCore G.hJHit G.hJTr G.hJFin G.hJmix

/-- Unconditional Piece 2 and independently closed Piece 3 yield
the complete frozen Step 1 given only rich Piece 1. -/
theorem cdxS2P2_step1_of_piece1Rich
    (hP1 : P1BStep3P181S3_S1_Piece1Rich) :
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus :=
  p1bStep3_p181s3_step1_of_rich_pieces hP1 cdxS1_clearSrawRich_uncond cdxS2P2_step1_piece2Rich_uncond

/-- Pillar B now requires exactly rich Piece 1. -/
theorem cdxS2P2_hP1B_v3_of_piece1Rich
    (hP1 : P1BStep3P181S3_S1_Piece1Rich) : hP1B_v3 :=
  p1bStep3_p181s3_hP1B_v3_of_rich_pieces hP1 cdxS1_clearSrawRich_uncond cdxS2P2_step1_piece2Rich_uncond

/-- Equivalent endpoint at the independently reduced rich Piece 1 kernel. -/
theorem cdxS2P2_hP1B_v3_of_graftEnvs
    (hEnv : P1BStep3P181S3_S1_PreparedGraftEnvs) : hP1B_v3 :=
  cdxS2P2_hP1B_v3_of_piece1Rich (p1bStep3_p181s3_s1_03_piece1Rich_of_preparedGraftEnvs hEnv)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS2P2_step1_piece2Rich_uncond
#print axioms Poincare4DModern.Core.cdxS2P2_step1_of_piece1Rich
#print axioms Poincare4DModern.Core.cdxS2P2_hP1B_v3_of_piece1Rich
#print axioms Poincare4DModern.Core.cdxS2P2_hP1B_v3_of_graftEnvs
