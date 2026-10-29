import LocalFamilyNativeOrientationTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBlockPositivePhysicalChanges
open ActualLocalFamilyNativeOrientation

/-- The actual CP3 Option Label block charts, with their exact physical sources.
No alternate finite atlas or successful orientation input is introduced. -/
def positiveBlockFamilyTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool),
    PositivePhysicalChanges (ThreeStageSmoothAtlas.blockMap sign)

end Poincare4D.ActualBlockPositivePhysicalChanges
#print axioms Poincare4D.ActualBlockPositivePhysicalChanges.positiveBlockFamilyTarget
