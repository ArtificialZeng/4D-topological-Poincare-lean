import B7RestrictedPortPersistence
import B7SharedAnnularSlide

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7InitialPrincipal

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open B7Roof (positiveFace)
open B7WholeExterior (positiveExterior)
open B7RestrictedRoof (principalOpen radii outside)
open B7AnnularAccess (outsideRoofPoint survivingOutsideFace)
open B7Shared (OutsidePoint sharedPoint sharedPoint_eq_oldOutside)

variable {Q : LevelTree}

def faceInclusion (Q : LevelTree) : C(↥(positiveExterior Q), ↥(positiveFace Q)) :=
  ContinuousMap.inclusion sdiff_subset

variable (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
local notation "D" => radii h41 G pin
local notation "R" => B7RestrictedRoof.principalRetraction h41 G pin
local notation "O" => B7RoofCover.principalRetraction D

def principalInclusion : C(↥(principalOpen h41 G pin), ↥(B7RoofCover.principal D)) :=
  ContinuousMap.inclusion (fun _ hx => hx.1.1)

def restrictedFaceIn : C(↥(positiveExterior Q),↥(principalOpen h41 G pin)) :=
  ContinuousMap.inclusion (B7RestrictedRoof.positive_subset_principal h41 G pin)

def oldFaceIn : C(↥(positiveFace Q),↥(B7RoofCover.principal D)) :=
  B7RoofCover.subsetMap (B7RoofCover.principalRetraction D).subset

/-- The old motion restricts literally to the restricted principal motion. -/
theorem principal_track (t : I) (x : ↥(principalOpen h41 G pin)) :
    principalInclusion h41 G pin ((R).track (t,x)) =
      (O).motion (t,principalInclusion h41 G pin x) :=
  Subtype.ext rfl

theorem retractions_natural :
    (faceInclusion Q).comp (R).retraction =
      (O).retract.comp (principalInclusion h41 G pin) := by
  apply ContinuousMap.ext
  intro x
  exact Subtype.ext (congrArg (fun y : ↥(B7RoofCover.principal D) => y.val)
    (principal_track h41 G pin 1 x))

theorem inclusions_natural :
    (principalInclusion h41 G pin).comp (restrictedFaceIn h41 G pin) =
      (oldFaceIn h41 G pin).comp (faceInclusion Q) := rfl

theorem restricted_retract_face (x : positiveExterior Q) :
    (R).retraction (restrictedFaceIn h41 G pin x) = x :=
  Subtype.ext (congrArg (fun y : ↥(principalOpen h41 G pin) => y.val)
    ((R).fixed (restrictedFaceIn h41 G pin x) x.property 1))

theorem old_retract_face (x : positiveFace Q) :
    (O).retract (oldFaceIn h41 G pin x) = x :=
  (O).retract_inclusion x

variable (p : OutsidePoint Q) (hp : (outsideRoofPoint Q p).val ∈ outside h41 G pin)
local notation "x" => survivingOutsideFace h41 G pin p hp

theorem face_common :
    faceInclusion Q x = sharedPoint Q p :=
  sharedPoint_eq_oldOutside p |>.symm

theorem principal_common :
    principalInclusion h41 G pin (restrictedFaceIn h41 G pin x) =
      oldFaceIn h41 G pin (sharedPoint Q p) :=
  (congrArg (oldFaceIn h41 G pin) (face_common h41 G pin p hp))

/-- The comparison uses the actual original common point as target base. -/
def facePi1 :
    FundamentalGroup ↥(positiveExterior Q) x →*
      FundamentalGroup ↥(positiveFace Q) (sharedPoint Q p) :=
  FundamentalGroup.mapOfEq (faceInclusion Q) (face_common h41 G pin p hp)

def principalPi1 :
    FundamentalGroup ↥(principalOpen h41 G pin) (restrictedFaceIn h41 G pin x) →*
      FundamentalGroup ↥(B7RoofCover.principal D) (oldFaceIn h41 G pin (sharedPoint Q p)) :=
  FundamentalGroup.mapOfEq (principalInclusion h41 G pin) (principal_common h41 G pin p hp)

def restrictedRead :
    FundamentalGroup ↥(principalOpen h41 G pin) (restrictedFaceIn h41 G pin x) →*
      FundamentalGroup ↥(positiveExterior Q) x :=
  FundamentalGroup.mapOfEq (R).retraction (restricted_retract_face h41 G pin x)

def oldRead :
    FundamentalGroup ↥(B7RoofCover.principal D) (oldFaceIn h41 G pin (sharedPoint Q p)) →*
      FundamentalGroup ↥(positiveFace Q) (sharedPoint Q p) :=
  FundamentalGroup.mapOfEq (O).retract (old_retract_face h41 G pin (sharedPoint Q p))

theorem pi1_natural :
    (facePi1 h41 G pin p hp).comp (restrictedRead h41 G pin p hp) =
      (oldRead h41 G pin p).comp (principalPi1 h41 G pin p hp) := by
  unfold facePi1 restrictedRead oldRead principalPi1
  rw [← B7RoofCover.fundamentalGroup_mapOfEq_comp, ← B7RoofCover.fundamentalGroup_mapOfEq_comp]
  generalize retractions_natural h41 G pin = e
  cases e
  rfl

theorem restrictedRead_bijective :
    Function.Bijective (restrictedRead h41 G pin p hp) :=
  DifferentialGeometry.Topology.fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    (R).equiv.symm _ _ (restricted_retract_face h41 G pin x)

theorem oldRead_bijective :
    Function.Bijective (oldRead h41 G pin p) :=
  DifferentialGeometry.Topology.fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    (O).homotopyEquiv _ _ (old_retract_face h41 G pin (sharedPoint Q p))

theorem principalPi1_injective_iff :
    Function.Injective (principalPi1 h41 G pin p hp) ↔
      Function.Injective (facePi1 h41 G pin p hp) := by
  have h (z : FundamentalGroup ↥(principalOpen h41 G pin) (restrictedFaceIn h41 G pin x)) :
      facePi1 h41 G pin p hp (restrictedRead h41 G pin p hp z) =
        oldRead h41 G pin p (principalPi1 h41 G pin p hp z) :=
    DFunLike.congr_fun (pi1_natural h41 G pin p hp) z
  constructor
  · intro hinj u v huv
    obtain ⟨u',rfl⟩ := (restrictedRead_bijective h41 G pin p hp).surjective u
    obtain ⟨v',rfl⟩ := (restrictedRead_bijective h41 G pin p hp).surjective v
    rw [h,h] at huv
    exact congrArg (restrictedRead h41 G pin p hp)
      (hinj ((oldRead_bijective h41 G pin p).injective huv))
  · intro hinj u v huv
    apply (restrictedRead_bijective h41 G pin p hp).injective
    apply hinj
    rw [h,h,huv]

theorem principalPi1_range_read :
    (principalPi1 h41 G pin p hp).range.map (oldRead h41 G pin p) =
      (facePi1 h41 G pin p hp).range := by
  rw [MonoidHom.map_range, ← pi1_natural]
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨restrictedRead h41 G pin p hp z,rfl⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨w,hw⟩ := (restrictedRead_bijective h41 G pin p hp).surjective z
    exact ⟨w,congrArg (facePi1 h41 G pin p hp) hw⟩

end Poincare4D.B7InitialPrincipal
