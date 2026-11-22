import B7PortPathTransport
import B7AnnularRoofComparison

/-! The exact correction relating the two paths to the old joint. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7RestrictedPort
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open B7RestrictedRoof (radii upperInput)
open B7WholeExterior (positiveExterior)
open B7AnnularAccess (oldJointRoof faceToOldRoof oldRootWhiskerViaAnnulus)

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
local notation "D" => radii h41 G pin
local notation "K" => upperInput h41 G pin

def commonBase : ↥(B7Roof.roof Q) :=
  (B7Roof.actualDeformation G pin).retract (B7UpperAccess.actualWitness K).base

variable (F : Set (PortIndex Q 0)) (a : PortIndex Q 0)
variable (x : positiveExterior Q) (hx : faceToOldRoof Q x = commonBase h41 G pin)

/-- The original common roof whisker, at the supplied same basepoint and the literal old joint. -/
def commonWhiskerAt : Path (faceToOldRoof Q x) (oldJointRoof G pin h41 a) :=
  (B7RoofCover.commonRoofWhisker K D F a).cast hx rfl

/-- The correction loop is based at the old joint. It first follows the old whisker backwards
and then follows the new root whisker extended by the old radial slide. -/
def conjugatingLoop : Path (oldJointRoof G pin h41 a) (oldJointRoof G pin h41 a) :=
  (commonWhiskerAt h41 G pin F a x hx).symm.trans (oldRootWhiskerViaAnnulus h41 G pin x a)

theorem commonWhisker_transport (u : FundamentalGroup ↥(B7Roof.roof Q) (faceToOldRoof Q x)) :
    let d := FundamentalGroup.fromPath ⟦conjugatingLoop h41 G pin F a x hx⟧
    FundamentalGroup.fundamentalGroupMulEquivOfPath (oldRootWhiskerViaAnnulus h41 G pin x a) u =
      d * FundamentalGroup.fundamentalGroupMulEquivOfPath (commonWhiskerAt h41 G pin F a x hx) u * d⁻¹ :=
  baseChange_whisker_relation (oldRootWhiskerViaAnnulus h41 G pin x a)
    (commonWhiskerAt h41 G pin F a x hx) u

/-- With a supplied initial bridge, compare the same two transports at a common source. -/
theorem commonWhisker_transport_via
    (bridge : Path (faceToOldRoof Q x) (commonBase h41 G pin))
    (u : FundamentalGroup ↥(B7Roof.roof Q) (faceToOldRoof Q x)) :
    let old : Path (faceToOldRoof Q x) (oldJointRoof G pin h41 a) :=
      bridge.trans (B7RoofCover.commonRoofWhisker K D F a)
    let p := oldRootWhiskerViaAnnulus h41 G pin x a
    let d := FundamentalGroup.fromPath ⟦old.symm.trans p⟧
    FundamentalGroup.fundamentalGroupMulEquivOfPath p u =
      d * FundamentalGroup.fundamentalGroupMulEquivOfPath old u * d⁻¹ :=
  baseChange_whisker_relation (oldRootWhiskerViaAnnulus h41 G pin x a)
    (bridge.trans (B7RoofCover.commonRoofWhisker K D F a)) u

end Poincare4D.B7RestrictedPort
