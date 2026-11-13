import PlacementGeometryR3

set_option autoImplicit false
namespace Poincare4D.SpinesR3Assembly
open FiniteBranchingPlumbingTower

/-- Exactly the R3 `GeometricTower.spines` field, at every finite stage.
This also supplies `SBDefiningData.spines` at stage five. No smooth fields
or geometric-placement existence are asserted. -/
def spinesR3Target : Prop :=
  ∀ (T : LevelTree) (m : ℕ), Nonempty (PlacementContractR3.Spines T m)

end Poincare4D.SpinesR3Assembly
