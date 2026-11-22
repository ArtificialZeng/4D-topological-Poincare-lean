import A9ZSupportMono
import A9ZInhabitantsR2

set_option autoImplicit false
namespace Poincare4D.A9Y
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree)
open A9X

/-! ### Exact frozen-type and axiom checks for R17 A9 continuation 2 -/

#check (@Row3GeometryR32.mono :
  ∀ {Q : LevelTree} {S : SmoothStage Q 2} {B B' : BendNeighborhoodR32 Q},
    Row3GeometryR32 Q S B → (∀ a, B a ⊆ B' a) → (∀ a, IsClosed (B' a)) → Row3GeometryR32 Q S B')

#check (@joinSupportR2 : ∀ {Q : LevelTree}, BendNeighborhoodR32 Q)
#check (@joinSupportR2_closed : ∀ {Q : LevelTree} (a : FiniteBranchingPlumbingTower.PortIndex Q 1), IsClosed (joinSupportR2 a))
#check (@joinSupport_subset_R2 : ∀ {Q : LevelTree} (a : FiniteBranchingPlumbingTower.PortIndex Q 1), joinSupport a ⊆ joinSupportR2 a)

#check (negativePinnedGeometryR2 :
  Row3GeometryR32 negativeUnaryTower negativePinnedR2.smoothStage joinSupportR2)

#check (positivePinnedGeometryR2 :
  Row3GeometryR32 unaryTower positivePinnedR2.smoothStage joinSupportR2)

#print axioms Row3GeometryR32.mono
#print axioms negativePinnedGeometryR2
#print axioms positivePinnedGeometryR2

end Poincare4D.A9Y
