import B7RestrictedPortCompare

/-! Transport the same marked annular loops through the actual port step. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7RestrictedPort
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open B7RestrictedRoof
open B7AnnularAccess
open B7WholeExterior (positiveExterior childExterior)
open DifferentialGeometry.Topology.VanKampen

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
variable (F : Set (PortIndex Q 0)) (a : PortIndex Q 0)
local notation "D" => radii h41 G pin
local notation "L" => stepLeft h41 G pin F a
local notation "R" => stepRight h41 G pin F a
local notation "L₀" => B7RoofCover.stepLeft D F a
local notation "b" => stepAnchor h41 G pin F a
local notation "b₀" => B7RoofCover.stepAnchor D F a
local notation "c" => annularAnchor h41 G pin a
local notation "T" => annulus h41 G pin a
local notation "hb" => stepAnchor_mem h41 G pin F a

def markedIntoOverlap : C(↥T, ↥(L ∩ R)) :=
  ⟨fun x =>
    let h := (overlapRetraction h41 G pin a).included x.property
    ⟨⟨x.val,Or.inr h.2⟩,Or.inl h.1,h.2⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩

def principalIntoLeft : C(↥(principalOpen h41 G pin), ↥L) :=
  ⟨fun x => ⟨⟨x.val,Or.inl (Or.inl x.property)⟩,Or.inl x.property⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩

def childIntoRight : C(↥(childOpen h41 G pin a), ↥R) :=
  ⟨fun x => ⟨⟨x.val,Or.inr x.property⟩,x.property⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩

/-- The actual upper legs carry the same marked annular loop as the accepted principal and
child legs, followed by inclusion into the finite step. -/
theorem marked_overlap_legs (p : Path c c) :
    let z := FundamentalGroup.fromPath ⟦p⟧
    let u := FundamentalGroup.map (markedIntoOverlap h41 G pin F a) c z
    (fundamentalGroupInterToLeft L R b hb).hom u =
      FundamentalGroup.map (principalIntoLeft h41 G pin F a) (leftAnnulusLeg h41 G pin a c)
        (FundamentalGroup.map (leftAnnulusLeg h41 G pin a) c z) ∧
    (fundamentalGroupInterToRight L R b hb).hom u =
      FundamentalGroup.map (childIntoRight h41 G pin F a) (rightAnnulusLeg h41 G pin a c)
        (FundamentalGroup.map (rightAnnulusLeg h41 G pin a) c z) := by
  dsimp only
  let m := markedIntoOverlap h41 G pin F a
  let z := FundamentalGroup.fromPath ⟦p⟧
  constructor
  · change FundamentalGroup.mapOfEq (interToLeft L R) _ _ = _
    rw [mapOfEq_same]
    have h₁ := DFunLike.congr_fun (B7Exterior.pi1_map_comp m (interToLeft L R) c) z
    have h₂ := DFunLike.congr_fun (B7Exterior.pi1_map_comp (leftAnnulusLeg h41 G pin a)
      (principalIntoLeft h41 G pin F a) c) z
    exact h₁.symm.trans h₂
  · change FundamentalGroup.mapOfEq (interToRight L R) _ _ = _
    rw [mapOfEq_same]
    have h₁ := DFunLike.congr_fun (B7Exterior.pi1_map_comp m (interToRight L R) c) z
    have h₂ := DFunLike.congr_fun (B7Exterior.pi1_map_comp (rightAnnulusLeg h41 G pin a)
      (childIntoRight h41 G pin F a) c) z
    exact h₁.symm.trans h₂

def markedIntoStep : C(↥T, ↥(stepSpace h41 G pin F a)) :=
  (subsetToAmbient L).comp ((interToLeft L R).comp (markedIntoOverlap h41 G pin F a))

theorem markedIntoStep_right :
    markedIntoStep h41 G pin F a =
      (subsetToAmbient R).comp ((interToRight L R).comp (markedIntoOverlap h41 G pin F a)) := by
  apply ContinuousMap.ext
  intro x
  exact Subtype.ext rfl

def oldStepToRoof : C(↥(B7RoofCover.stepSpace D F a), ↥(B7Roof.roof Q)) :=
  ContinuousMap.inclusion (B7RoofCover.step_subset D F a)

theorem stepSlide_to_roof :
    (stepSlide h41 G pin F a).map (oldStepToRoof h41 G pin F a).continuous =
      oldAnnularSlide G pin h41 a := by
  apply Path.ext
  funext t
  exact Subtype.ext rfl

private theorem cast_loop_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {x y : X} (e : x = y) (p : Path y y) :
    FundamentalGroup.mapOfEq f (congrArg f e) (FundamentalGroup.fromPath ⟦p.cast e e⟧) =
      FundamentalGroup.map f y (FundamentalGroup.fromPath ⟦p⟧) := by
  subst y
  rw [mapOfEq_same]
  rfl

private theorem map_path_read {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X,Y)) (g : C(Y,Z)) {x : X} (p : Path x x) :
    FundamentalGroup.map g (f x) (FundamentalGroup.fromPath ⟦p.map f.continuous⟧) =
      FundamentalGroup.map (g.comp f) x (FundamentalGroup.fromPath ⟦p⟧) :=
  (congrArg (FundamentalGroup.map g (f x)) (ActualLowSpinePi1Proof.map_fromPath f p).symm).trans
    (DFunLike.congr_fun (B7Exterior.pi1_map_comp f g x) (FundamentalGroup.fromPath ⟦p⟧)).symm

/-- The root marked read through the actual restricted principal retraction, at the old joint. -/
def rootMarkedClass (p : Path c c) : FundamentalGroup ↥(B7Roof.roof Q) (oldJointRoof G pin h41 a) :=
  let f := leftAnnulusLeg h41 G pin a
  let j := faceToOldRoof Q
  let e := congrArg (fun g : C(↥T,↥(positiveExterior Q)) => g c) (leftLeg_retract h41 G pin a)
  oldAnnularBaseChange G pin h41 a
    (FundamentalGroup.mapOfEq j (congrArg j e)
      (FundamentalGroup.map (principalRetraction h41 G pin).retraction (f c)
        (FundamentalGroup.map f c (FundamentalGroup.fromPath ⟦p⟧))))

/-- The child marked read through the actual restricted child retraction, at the old joint. -/
def childMarkedClass (p : Path c c) : FundamentalGroup ↥(B7Roof.roof Q) (oldJointRoof G pin h41 a) :=
  let f := rightAnnulusLeg h41 G pin a
  let j := childToOldRoof h41 G pin a
  let e := congrArg (fun g : C(↥T,↥(childExterior h41 G pin a)) => g c) (rightLeg_retract h41 G pin a)
  oldAnnularBaseChange G pin h41 a
    (FundamentalGroup.mapOfEq j (congrArg j e)
      (FundamentalGroup.map (childRetraction h41 G pin a).retraction (f c)
        (FundamentalGroup.map f c (FundamentalGroup.fromPath ⟦p⟧))))

theorem rootMarkedClass_read (p : Path c c) :
    rootMarkedClass h41 G pin a p =
      oldAnnularBaseChange G pin h41 a (FundamentalGroup.map
        ((faceToOldRoof Q).comp (annulusIntoFace h41 G pin a)) c (FundamentalGroup.fromPath ⟦p⟧)) := by
  unfold rootMarkedClass
  dsimp only
  rw [leftAnnularLoop_read, cast_loop_map]
  exact congrArg (oldAnnularBaseChange G pin h41 a)
    (map_path_read (annulusIntoFace h41 G pin a) (faceToOldRoof Q) p)

theorem childMarkedClass_read (p : Path c c) :
    childMarkedClass h41 G pin a p =
      oldAnnularBaseChange G pin h41 a (FundamentalGroup.map
        ((childToOldRoof h41 G pin a).comp (annulusIntoChild h41 G pin a)) c
        (FundamentalGroup.fromPath ⟦p⟧)) := by
  unfold childMarkedClass
  dsimp only
  rw [rightAnnularLoop_read, cast_loop_map]
  exact congrArg (oldAnnularBaseChange G pin h41 a)
    (map_path_read (annulusIntoChild h41 G pin a) (childToOldRoof h41 G pin a) p)

/-- The actual ambient vertex comparison reads the two retracted marked loops at the old joint. -/
theorem marked_step_reads (p : Path c c) :
    let u := FundamentalGroup.map (markedIntoStep h41 G pin F a) c (FundamentalGroup.fromPath ⟦p⟧)
    let z := FundamentalGroup.map (oldStepToRoof h41 G pin F a) b₀ (compareStep h41 G pin F a u)
    z = rootMarkedClass h41 G pin a p ∧ z = childMarkedClass h41 G pin a p := by
  dsimp only
  rw [rootMarkedClass_read,childMarkedClass_read,← oldRoof_based_annular_read h41 G pin a p]
  let j := oldStepToRoof h41 G pin F a
  let i := toOldStep h41 G pin F a
  let m := markedIntoStep h41 G pin F a
  let z := FundamentalGroup.fromPath ⟦p⟧
  have hm : FundamentalGroup.map j (i b) (FundamentalGroup.map i b (FundamentalGroup.map m c z)) =
      FundamentalGroup.map ((faceToOldRoof Q).comp (annulusIntoFace h41 G pin a)) c z := by
    have h₁ := DFunLike.congr_fun (B7Exterior.pi1_map_comp i j b) (FundamentalGroup.map m c z)
    have h₂ := DFunLike.congr_fun (B7Exterior.pi1_map_comp m (j.comp i) c) z
    exact h₁.symm.trans h₂.symm
  have hp := stepSlide_to_roof h41 G pin F a
  have he := (map_baseChange j (stepSlide h41 G pin F a)
    (FundamentalGroup.map i b (FundamentalGroup.map m c z))).trans
    (congrArg₂ (fun (q : Path (oldAnchorRoof G pin h41 a) (oldJointRoof G pin h41 a))
      (v : FundamentalGroup ↥(B7Roof.roof Q) (oldAnchorRoof G pin h41 a)) =>
      FundamentalGroup.fundamentalGroupMulEquivOfPath q v) hp hm)
  exact ⟨he,he⟩

end Poincare4D.B7RestrictedPort
