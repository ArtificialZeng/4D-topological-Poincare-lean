import R3CAssemblyR31

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 512
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R31
open Thm51Rows34
open Thm51Rows34.R2 (AnnulusCircle BlockPin EmbeddedShadowAnnulus EmbeddedShadowCollar)
open PlacementContractR3
open FiniteBranchingPlumbingTower (LevelTree)
open Row4Design (theorem41Strong embeddedShadowStrong)

/-- Exact same-placement shadow residue, allowing any shadow with the frozen reads. -/
def actualShadowTarget (h41 : theorem41Strong) : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 3) (pin : BlockPin G),
    Nonempty (EmbeddedShadowCollar (actualGraft h41 G pin).I 3 le_rfl)

theorem embeddedShadowStrong_of_actual (h41 : theorem41Strong) (hs : graftTarget h41)
    (hπ : graftPi1Target h41) (hshadow : actualShadowTarget h41) : embeddedShadowStrong := by
  intro Q G pin
  let R := smoothActualGraft h41 G pin (hs Q G pin)
  exact ⟨R,Row34R3.actualGraft_agrees h41 G pin (hs Q G pin),hπ.1 Q G pin,hπ.2 Q G pin,
    hshadow Q G pin⟩

end Poincare4D.Row34R31
