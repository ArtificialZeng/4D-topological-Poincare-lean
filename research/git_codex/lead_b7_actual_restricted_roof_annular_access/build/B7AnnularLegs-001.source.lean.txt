import B7AnnularRootPaths
import B7ExteriorComparison

/-! Paths to the common surviving anchor and the literal left and right based inclusions. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7AnnularAccess
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open B7RestrictedRoof
open B7WholeExterior (positiveExterior childExterior restrictedRoof roofInclusion)
open B7Exterior (RetractionTrack)

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)

def annulusIntoFace (a : PortIndex Q 0) : C(↥(annulus h41 G pin a), ↥(positiveExterior Q)) :=
  ContinuousMap.inclusion (fun x h => ((Set.ext_iff.mp (endpoint_overlap h41 G pin a) x).2 h).1)

def annulusIntoChild (a : PortIndex Q 0) : C(↥(annulus h41 G pin a), ↥(childExterior h41 G pin a)) :=
  ContinuousMap.inclusion (fun x h => ((Set.ext_iff.mp (endpoint_overlap h41 G pin a) x).2 h).2)

def leftAnnulusLeg (a : PortIndex Q 0) :
    C(↥(annulus h41 G pin a), ↥(principalOpen h41 G pin)) :=
  ContinuousMap.inclusion ((overlapRetraction h41 G pin a).included.trans inter_subset_left)

def rightAnnulusLeg (a : PortIndex Q 0) :
    C(↥(annulus h41 G pin a), ↥(childOpen h41 G pin a)) :=
  ContinuousMap.inclusion ((overlapRetraction h41 G pin a).included.trans inter_subset_right)

theorem leftLeg_retract (a : PortIndex Q 0) :
    (principalRetraction h41 G pin).retraction.comp (leftAnnulusLeg h41 G pin a) =
      annulusIntoFace h41 G pin a := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun z : principalOpen h41 G pin => z.val) ((principalRetraction h41 G pin).fixed
    (leftAnnulusLeg h41 G pin a x) (annulusIntoFace h41 G pin a x).property 1)

theorem rightLeg_retract (a : PortIndex Q 0) :
    (childRetraction h41 G pin a).retraction.comp (rightAnnulusLeg h41 G pin a) =
      annulusIntoChild h41 G pin a := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun z : childOpen h41 G pin a => z.val) ((childRetraction h41 G pin a).fixed
    (rightAnnulusLeg h41 G pin a x) (annulusIntoChild h41 G pin a x).property 1)

private theorem map_loop_read {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (r : C(Y,Z)) (k : C(X,Z)) (he : r.comp f = k) (b : X) (p : Path b b) :
    let e := congrArg (fun g : C(X,Z) => g b) he
    FundamentalGroup.map r (f b) (FundamentalGroup.map f b (FundamentalGroup.fromPath ⟦p⟧)) =
      FundamentalGroup.fromPath ⟦(p.map k.continuous).cast e e⟧ := by
  dsimp only
  rw [ActualLowSpinePi1Proof.map_fromPath, ActualLowSpinePi1Proof.map_fromPath]
  apply congrArg (fun q : Path (r (f b)) (r (f b)) => FundamentalGroup.fromPath ⟦q⟧)
  rw [Path.map_map]
  apply Path.ext
  funext t
  exact congrArg (fun g : C(X,Z) => g (p t)) he

theorem leftAnnularLoop_read (a : PortIndex Q 0)
    (p : Path (annularAnchor h41 G pin a) (annularAnchor h41 G pin a)) :
    let b := annularAnchor h41 G pin a
    let f := leftAnnulusLeg h41 G pin a
    let k := annulusIntoFace h41 G pin a
    let e := congrArg (fun g : C(↥(annulus h41 G pin a), ↥(positiveExterior Q)) => g b)
      (leftLeg_retract h41 G pin a)
    FundamentalGroup.map (principalRetraction h41 G pin).retraction (f b)
        (FundamentalGroup.map f b (FundamentalGroup.fromPath ⟦p⟧)) =
      FundamentalGroup.fromPath ⟦(p.map k.continuous).cast e e⟧ :=
  map_loop_read _ _ _ (leftLeg_retract h41 G pin a) _ p

theorem rightAnnularLoop_read (a : PortIndex Q 0)
    (p : Path (annularAnchor h41 G pin a) (annularAnchor h41 G pin a)) :
    let b := annularAnchor h41 G pin a
    let f := rightAnnulusLeg h41 G pin a
    let k := annulusIntoChild h41 G pin a
    let e := congrArg (fun g : C(↥(annulus h41 G pin a), ↥(childExterior h41 G pin a)) => g b)
      (rightLeg_retract h41 G pin a)
    FundamentalGroup.map (childRetraction h41 G pin a).retraction (f b)
        (FundamentalGroup.map f b (FundamentalGroup.fromPath ⟦p⟧)) =
      FundamentalGroup.fromPath ⟦(p.map k.continuous).cast e e⟧ :=
  map_loop_read _ _ _ (rightLeg_retract h41 G pin a) _ p

def principalAnnularWhisker (x : positiveExterior Q) (a : PortIndex Q 0) :
    Path (ContinuousMap.inclusion (positive_subset_principal h41 G pin) x)
      (leftAnnulusLeg h41 G pin a (annularAnchor h41 G pin a)) :=
  (rootAnnularPath h41 G pin x a).map
    (ContinuousMap.inclusion (positive_subset_principal h41 G pin)).continuous

def childAnnularPath (a : PortIndex Q 0) (x : childExterior h41 G pin a) :
    Path x (annulusIntoChild h41 G pin a (annularAnchor h41 G pin a)) := by
  have h := B7Exterior.theorem42_child_localNegligible h41 G pin a
  letI : PathConnectedSpace (childExterior h41 G pin a) := h.choose_spec.1
  exact PathConnectedSpace.somePath _ _

def childAnnularWhisker (a : PortIndex Q 0) (x : childExterior h41 G pin a) :
    Path (ContinuousMap.inclusion (childRetraction h41 G pin a).included x)
      (rightAnnulusLeg h41 G pin a (annularAnchor h41 G pin a)) :=
  (childAnnularPath h41 G pin a x).map
    (ContinuousMap.inclusion (childRetraction h41 G pin a).included).continuous

theorem principal_whisker_fixed (x : positiveExterior Q) (a : PortIndex Q 0) (u t : I) :
    (principalRetraction h41 G pin).track (u,principalAnnularWhisker h41 G pin x a t) =
      principalAnnularWhisker h41 G pin x a t :=
  (principalRetraction h41 G pin).fixed _ ((rootAnnularPath h41 G pin x a t).property) u

theorem child_whisker_fixed (a : PortIndex Q 0) (x : childExterior h41 G pin a) (u t : I) :
    (childRetraction h41 G pin a).track (u,childAnnularWhisker h41 G pin a x t) =
      childAnnularWhisker h41 G pin a x t :=
  (childRetraction h41 G pin a).fixed _ ((childAnnularPath h41 G pin a x t).property) u

/-- The literal original outside-product point on the stage positive face. -/
def outsideRoofPoint (Q : LevelTree)
    (p : B7PositiveRoot.OutsideRim (Q.kinkCount 0 (FiniteBranchingPlumbingTower.rootVertex Q))) :
    ↥(B7Roof.positiveFace Q) :=
  B7PositiveRoot.positiveBoundaryIntoRoof Q (B7PositiveRoot.outsideToPositive (B7Roof.sign Q) p)

def survivingOutsideFace
    (p : B7PositiveRoot.OutsideRim (Q.kinkCount 0 (FiniteBranchingPlumbingTower.rootVertex Q)))
    (hp : (outsideRoofPoint Q p).val ∈ outside h41 G pin) : positiveExterior Q :=
  ⟨(outsideRoofPoint Q p).val,
    (Set.ext_iff.mp (B7WholeExterior.positiveExterior_eq h41 G pin) _).2 ⟨(outsideRoofPoint Q p).property,hp⟩⟩

/-- A full literal principal whisker from any supplied safe original outside-product point. -/
def outsideAnnularWhisker
    (p : B7PositiveRoot.OutsideRim (Q.kinkCount 0 (FiniteBranchingPlumbingTower.rootVertex Q)))
    (hp : (outsideRoofPoint Q p).val ∈ outside h41 G pin) (a : PortIndex Q 0) :
    Path (ContinuousMap.inclusion (positive_subset_principal h41 G pin)
      (survivingOutsideFace h41 G pin p hp))
      (leftAnnulusLeg h41 G pin a (annularAnchor h41 G pin a)) :=
  principalAnnularWhisker h41 G pin (survivingOutsideFace h41 G pin p hp) a

end Poincare4D.B7AnnularAccess
