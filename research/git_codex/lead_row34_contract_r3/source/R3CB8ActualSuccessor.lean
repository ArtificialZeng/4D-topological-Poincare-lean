import R3CB8ChainAppend
import R3CB8ShadowConsumer
import R3CB8CorrectionReduction

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R31
open PlacementContractR3 Thm51Rows34
open Thm51Rows34.R2 (BlockPin)
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Row4Design (theorem41Strong theorem43Strong)
open Row34R3 (CollarChain PortCollar)

/-- The remaining same-placement successor: choose an injective matching
of original ports with corrected annuli on the fixed next graft. Its top
is the unique lift of the preceding collar's bottom, port by port. -/
def actualMatchedPortTarget (h41 : theorem41Strong) (hs : graftTarget h41) : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 3) (w : ℕ) (C : CollarChain G w),
    let P := C.stage (Fin.last w)
    let R := smoothActualGraft h41 P.tower P.pin (hs P.tree P.tower P.pin)
    ∃ p : PortIndex Q 3 → PortIndex P.tree 3, Function.Injective p ∧
      ∃ A : PortCollar P.tower.smoothStage R.into Q p,
        ∀ a z, A.annulus a (z,1) = lastBottom C a z

theorem matchedSuccessorTarget_of_actual (h41 : theorem41Strong) (hs : graftTarget h41)
    (hπ : graftPi1Target h41) (hA : actualMatchedPortTarget h41 hs) : matchedSuccessorTarget := by
  intro Q G _ w C
  let P := C.stage (Fin.last w)
  let R := smoothActualGraft h41 P.tower P.pin (hs P.tree P.tower P.pin)
  obtain ⟨p,hp,A,hAeq⟩ := hA Q G w C
  exact ⟨⟨R,Row34R3.actualGraft_agrees h41 P.tower P.pin (hs P.tree P.tower P.pin),
    hπ.1 P.tree P.tower P.pin,hπ.2 P.tree P.tower P.pin,p,hp,A,hAeq⟩⟩

theorem theorem43Strong_of_actual (h41 : theorem41Strong) (hs : graftTarget h41)
    (hπ : graftPi1Target h41) (hS : actualShadowTarget h41) (hC : actualSelectedCollarTarget h41)
    (hA : actualMatchedPortTarget h41 hs) (hV : Row34R3.triangularStageTarget)
    (h5 : Row34R3.addendumFiveTarget) : theorem43Strong := by
  have h0 := cleanCollarStrong_of_actual h41 hs hπ hS hC
  exact Row34R3.theorem43Strong_of Row34R3.restrictTowerTarget_holds
    (collarChainTarget_of_matched h0 (matchedSuccessorTarget_of_actual h41 hs hπ hA)) hV h5

end Poincare4D.Row34R31
