import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_55_CloseRichPiece2_4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_73_HPPushedTube4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000

noncomputable section
noncomputable section

namespace Poincare4DModern.Core

/-- Actual full rich Piece 2, with all preprocessing, movement, annular
gluing, and exact-collar tubing constructed, not assumed. -/
theorem cdxUltra3A_piece2Rich_uncond : P1BStep3P181S3_S1_Piece2Rich := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0 P0 P1 S_clean hSfor hScap hSA1 hSD hSmix
  obtain ⟨HP⟩ := m2_04d1a_build_handlePrep hCol P1 S_clean hSA1 hSD hSmix
  obtain ⟨G⟩ := cdxUltra3A_pushedBufferedData P1 S_clean HP hCol hSfor hScap hSmix
  exact cdxUltra3A_HP_pushed_tube P1 S_clean HP hCol hSfor hSA1 hSmix
    G.b G.bᵢ G.C G.I G.J G.η G.τ G.s G.κ G.hη G.hτ G.hs G.hκ G.hCi G.hCpw
    G.hAnn G.hCBdy G.hCP G.hCS G.hCmix G.hInit G.hJi G.hJpw G.hJAnn G.hJKeep
    G.hJP G.hJS G.hJCore G.hJHit G.hJTr G.hJFin G.hJmix

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_piece2Rich_uncond
