import A9XNegativeA93
import A9XNegativeProperTrack4

noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (PortIndex)

def negativePinnedR32 : GeometricTower negativeUnaryTower 2 :=
  Row34R3.pinnedTower negativeUnaryTower 2 negativeUnary_low

theorem negativePinnedR32_pin : BlockPin negativePinnedR32 :=
  Row34R3.pinnedTower_pin negativeUnaryTower 2 negativeUnary_low

theorem negativeUnaryPort_unique (a : PortIndex negativeUnaryTower 1) : a = negativeUnaryPort := by
  rcases a with ⟨v,k⟩
  have hv : v = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance _ _
  subst v
  have hk : k = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance _ _
  subst k
  rfl

def negativePinnedTrackR32 (a : PortIndex negativeUnaryTower 1) :
    C(unitInterval × Plane,Complement negativeUnaryTower) := negativeCoreTrack a rfl

def negativePinnedCoreR32 (a : PortIndex negativeUnaryTower 1) :
    C(Plane,Complement negativeUnaryTower) := negativeRoundedCore a rfl

theorem negativePinnedTrackR32_spec (a : PortIndex negativeUnaryTower 1) :
    IsProperMap (negativePinnedTrackR32 a) ∧ IsClosed (negativeBendNeighborhood a) ∧
      (∀ z, negativePinnedTrackR32 a (0,z) = actualExtendedCore negativeUnaryTower a z) ∧
      (∀ z, negativePinnedTrackR32 a (1,z) = negativePinnedCoreR32 a z) ∧
      (∀ m z, z ∉ negativeBendNeighborhood a →
        negativePinnedTrackR32 a (m,z) = actualExtendedCore negativeUnaryTower a z) ∧
      IsProperMap (negativePinnedCoreR32 a) :=
  ⟨negativeCoreTrack_proper a rfl,negativeBendNeighborhood_closed a,
    negativeCoreTrack_zero a rfl,negativeCoreTrack_one a rfl,negativeCoreTrack_fixed a rfl,
    negativeRoundedCore_proper a rfl⟩

def negativePinnedCoreBaseR32 : Complement negativeUnaryTower :=
  negativePinnedCoreR32 negativeUnaryPort 0

def negativePinnedCoreR32_based (a : PortIndex negativeUnaryTower 1) :
    BasedSurface (negativePinnedCoreR32 a) negativePinnedCoreBaseR32 := by
  rw [negativeUnaryPort_unique a]
  exact ⟨0,Path.refl _,fun z => Path.segment (0 : ℂ) z⟩

end Poincare4D.A9X
