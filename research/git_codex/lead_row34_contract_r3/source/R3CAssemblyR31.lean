import R3CStatementsR31
import R3CInhabit

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.Row34R31
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 Thm51Rows34
open Thm51Rows34.R2 (BlockPin)
open Row4Design (Reembedding theorem41Strong theorem42Strong theorem43Strong theorem44Strong embeddedShadowStrong)

def smoothActualGraft {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3)
    (pin : BlockPin G) (h : Row34R3.actualPlacementSmooth h41 G pin) :
    Reembedding G 3 := (Row34R3.actualGraft h41 G pin h).whole

theorem theorem42Strong_of (h41 : theorem41Strong) (hs : graftTarget h41)
    (hp : graftPi1Target h41) : theorem42Strong := by
  intro Q G pin
  let R := smoothActualGraft h41 G pin (hs Q G pin)
  exact ⟨R,Row34R3.actualGraft_agrees h41 G pin (hs Q G pin),
    hp.1 Q G pin,hp.2 Q G pin⟩

theorem theorem44Strong_of (h43 : theorem43Strong) (hgraft : graftSevenTarget)
    (hadd : addendumSevenTarget) : theorem44Strong := by
  intro Q G pin
  let P := sevenBranches G pin
  have hJ : ∀ a, ∃ R : Reembedding (P a).tower 4,
      R.AgreesUpTo 2 (by decide) (by decide) ∧ R.into.Negligible (P a).tower.spines ∧
        R.into.Nullity := fun a => h43 _ (P a).tower (P a).pin
  choose J hJa hJn hJz using hJ
  obtain ⟨W,hW⟩ := hgraft Q G pin J hJa
  exact hadd Q G pin J hJa hJn hJz W hW

theorem row4_of_strong_inputs (h41 : theorem41Strong)
    (hgraft : graftTarget h41) (hpi : graftPi1Target h41)
    (hs : embeddedShadowStrong) (hc : Row34R3.collarCorrectionTarget)
    (hstep : Row34R3.collarChainStepTarget) (hV : Row34R3.triangularStageTarget)
    (hfive : Row34R3.addendumFiveTarget) (hseven : graftSevenTarget)
    (hadd : addendumSevenTarget) :
    R2.theorem41Target ∧ R2.theorem42Target ∧ R2.theorem43Target ∧ R2.theorem44Target ∧
      R2.embeddedShadowTarget ∧ Row34R3.cleanCollarTarget := by
  let hcc := Row34R3.cleanCollarStrong_of hs hc
  let h43 := Row34R3.theorem43Strong_of Row34R3.restrictTowerTarget_holds
    (Row34R3.collarChainTarget_of hcc hstep) hV hfive
  exact ⟨Row4Design.theorem41Target_of_strong h41,
    Row4Design.theorem42Target_of_strong (theorem42Strong_of h41 hgraft hpi),
    Row4Design.theorem43Target_of_strong h43,
    Row4Design.theorem44Target_of_strong (theorem44Strong_of h43 hseven hadd),
    Row4Design.embeddedShadowTarget_of_strong hs,Row34R3.cleanCollarTarget_of_strong hcc⟩

end Poincare4D.Row34R31
