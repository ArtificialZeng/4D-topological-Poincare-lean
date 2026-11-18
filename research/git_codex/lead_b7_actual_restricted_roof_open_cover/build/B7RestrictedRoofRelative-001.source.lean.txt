import B7RestrictedRoofRetractions

/-! Literal subtype identifications for the open sets of the restricted roof itself. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7RestrictedRoof
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower Stage)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open B7WholeExterior (restrictedRoof positiveExterior childExterior)
open B7Exterior (RetractionTrack relativeHomeo)

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)

theorem relative_covers :
    relative h41 G pin (principalOpen h41 G pin) ∪ (⋃ a, relative h41 G pin (childOpen h41 G pin a)) =
      (univ : Set ↥(restrictedRoof h41 G pin)) := by
  apply eq_univ_of_forall
  intro x
  rcases (Set.ext_iff.mp (covers h41 G pin) x.val).2 x.property with hp | hc
  · exact Or.inl hp
  · obtain ⟨a,ha⟩ := mem_iUnion.mp hc
    exact Or.inr (mem_iUnion.mpr ⟨a,ha⟩)

private def toRelative {A E : Set (Stage Q 3)} (R : RetractionTrack A E)
    (hA : A ⊆ restrictedRoof h41 G pin) :
    ↥(relative h41 G pin E) ≃ₕ ↥(relative h41 G pin A) :=
  ((relativeHomeo (R.included.trans hA)).symm.toHomotopyEquiv.trans R.equiv).trans
    (relativeHomeo hA).toHomotopyEquiv

private theorem principal_subset_roof :
    principalOpen h41 G pin ⊆ restrictedRoof h41 G pin := by
  rw [← covers h41 G pin]
  exact subset_union_left

private theorem child_subset_roof (a : PortIndex Q 0) :
    childOpen h41 G pin a ⊆ restrictedRoof h41 G pin := by
  rw [← covers h41 G pin]
  exact (subset_iUnion _ a).trans subset_union_right

def principalRelativeEquiv :
    ↥(relative h41 G pin (positiveExterior Q)) ≃ₕ ↥(relative h41 G pin (principalOpen h41 G pin)) :=
  toRelative h41 G pin (principalRetraction h41 G pin) (principal_subset_roof h41 G pin)

def childRelativeEquiv (a : PortIndex Q 0) :
    ↥(relative h41 G pin (childExterior h41 G pin a)) ≃ₕ ↥(relative h41 G pin (childOpen h41 G pin a)) :=
  toRelative h41 G pin (childRetraction h41 G pin a) (child_subset_roof h41 G pin a)

def overlapRelativeEquiv (a : PortIndex Q 0) :
    ↥(relative h41 G pin (annulus h41 G pin a)) ≃ₕ
      ↥(relative h41 G pin (principalOpen h41 G pin ∩ childOpen h41 G pin a)) :=
  toRelative h41 G pin (overlapRetraction h41 G pin a)
    (inter_subset_left.trans (principal_subset_roof h41 G pin))

end Poincare4D.B7RestrictedRoof
