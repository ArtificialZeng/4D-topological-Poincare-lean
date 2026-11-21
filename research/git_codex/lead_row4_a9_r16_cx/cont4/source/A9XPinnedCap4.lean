import A9XGluedCap4
import A9XNegativePin4
import R3v2Transfer

noncomputable section
set_option autoImplicit false
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2

def positivePinnedOutputR32 : OutputsR32 unaryTower :=
  (r2_row3OutputTarget_holds unaryTower (Row34R3.unary_low 2)).some

def negativePinnedOutputR32 : OutputsR32 negativeUnaryTower :=
  (r2_row3OutputTarget_holds negativeUnaryTower negativeUnary_low).some

def positivePinnedGluedCapR32 (b : Bool) : C(unitInterval × UnitDisk,Complement unaryTower) :=
  unfoldedGluedCapTrack positivePinnedOutputR32 unaryPort b
    Row34R3.witnessedRadius Row34R3.witnessedRadius_bounds

def negativePinnedGluedCapR32 (b : Bool) : C(unitInterval × UnitDisk,Complement negativeUnaryTower) :=
  unfoldedGluedCapTrack negativePinnedOutputR32 negativeUnaryPort b
    Row34R3.witnessedRadius Row34R3.witnessedRadius_bounds

end Poincare4D.A9X
