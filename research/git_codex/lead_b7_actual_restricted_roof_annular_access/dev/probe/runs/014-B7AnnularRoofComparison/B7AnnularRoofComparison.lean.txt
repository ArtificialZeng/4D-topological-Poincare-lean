import B7AnnularLegs
import B7AnnularOldRadial

/-! The two literal annular inclusions in the old roof and their based bridge. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7AnnularAccess
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open B7WholeExterior (positiveExterior childExterior childExterior_eq)
open B7RestrictedRoof (annulus annularAnchor)

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)

def childToOldRoof (a : PortIndex Q 0) :
    C(↥(childExterior h41 G pin a), ↥(B7Roof.roof Q)) :=
  ContinuousMap.inclusion (fun _ hx => Or.inr (B7RoofCover.subset_upper a hx.1))

def childToExterior (a : PortIndex Q 0) :
    C(↥(childExterior h41 G pin a), (B7Theorem42Actual.actualPlacement h41 G pin).I.Outside) :=
  ContinuousMap.inclusion (fun x hx => ((Set.ext_iff.mp (childExterior_eq h41 G pin a) x).1 hx).2)

theorem oldRoof_retract_child (a : PortIndex Q 0) :
    ((B7Roof.actualDeformation G pin).retract.comp
      ((B7Theorem42Actual.actualPlacement h41 G pin).I.outsideInclusion G.spines
        (B7WholeExterior.lowerSpine_subset h41 G pin))).comp (childToExterior h41 G pin a) =
      childToOldRoof h41 G pin a := by
  apply ContinuousMap.ext
  intro x
  exact (B7Roof.actualDeformation G pin).retract_inclusion (childToOldRoof h41 G pin a x)

/-- Both based annular legs have the same pointwise old-roof image. -/
theorem oldRoof_legs_agree (a : PortIndex Q 0) :
    (faceToOldRoof Q).comp (annulusIntoFace h41 G pin a) =
      (childToOldRoof h41 G pin a).comp (annulusIntoChild h41 G pin a) := by
  apply ContinuousMap.ext
  intro x
  exact Subtype.ext rfl

theorem oldRoof_retracted_legs_agree (a : PortIndex Q 0) :
    (faceToOldRoof Q).comp ((B7RestrictedRoof.principalRetraction h41 G pin).retraction.comp (leftAnnulusLeg h41 G pin a)) =
      (childToOldRoof h41 G pin a).comp
        ((B7RestrictedRoof.childRetraction h41 G pin a).retraction.comp (rightAnnulusLeg h41 G pin a)) := by
  rw [leftLeg_retract, rightLeg_retract]
  exact oldRoof_legs_agree h41 G pin a

/-- Reading an annular loop on the root or child side and then sliding its basepoint gives
the same class at the original joint in the old roof. -/
theorem oldRoof_based_annular_read (a : PortIndex Q 0)
    (p : Path (annularAnchor h41 G pin a) (annularAnchor h41 G pin a)) :
    let b := annularAnchor h41 G pin a
    let f := (faceToOldRoof Q).comp (annulusIntoFace h41 G pin a)
    let g := (childToOldRoof h41 G pin a).comp (annulusIntoChild h41 G pin a)
    oldAnnularBaseChange G pin h41 a (FundamentalGroup.map f b (FundamentalGroup.fromPath ⟦p⟧)) =
      oldAnnularBaseChange G pin h41 a (FundamentalGroup.map g b (FundamentalGroup.fromPath ⟦p⟧)) := rfl

include h41 G pin in
theorem positiveExterior_pathConnected_of_port (a : PortIndex Q 0) :
    IsPathConnected (positiveExterior Q) :=
  positiveExterior_pathConnected_of_nonempty h41 G pin ⟨_,(anchorFace h41 G pin a).property⟩

/-- The root-side connector followed by the actual marked slide in the old roof. -/
def oldRootWhiskerViaAnnulus (x : positiveExterior Q) (a : PortIndex Q 0) :
    Path (faceToOldRoof Q x) (oldJointRoof G pin h41 a) :=
  ((rootAnnularPath h41 G pin x a).map (faceToOldRoof Q).continuous).trans
    (oldAnnularSlide G pin h41 a)

end Poincare4D.B7AnnularAccess
