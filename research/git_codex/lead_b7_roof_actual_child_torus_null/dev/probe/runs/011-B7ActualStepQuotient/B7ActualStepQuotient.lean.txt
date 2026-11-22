import B7ActualChildTorusStep
import B7TrivialLegPushout
import DifferentialGeometry.Topology.FundamentalGroup.HomotopyEquiv

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology CategoryTheory
open scoped ContinuousMap
namespace Poincare4D.B7RoofCover

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Row4Design (branchSet)
open DifferentialGeometry.Topology (fundamentalGroupMulEquivOfHomotopyEquiv)
open DifferentialGeometry.Topology.VanKampen

variable {Q : LevelTree} {J : Input Q} (D : Radii J)
variable (F : Set (PortIndex Q 0)) (a : PortIndex Q 0)

abbrev stepLeftArrow :=
  fundamentalGroupInterToLeft (stepLeft D F a) (stepRight D F a)
    (stepAnchor D F a) (stepAnchor_mem D F a)

abbrev stepLeftAmbient :=
  fundamentalGroupLeftToAmbient (stepLeft D F a) (stepAnchor D F a) (stepAnchor_mem D F a).1

abbrev stepRightAmbient :=
  fundamentalGroupRightToAmbient (stepRight D F a) (stepAnchor D F a) (stepAnchor_mem D F a).2

abbrev StepGroup := FundamentalGroup ↥(stepSpace D F a) (stepAnchor D F a)
abbrev StepLeftGroup := FundamentalGroup ↥(stepLeft D F a)
  (leftBasepoint (stepLeft D F a) (stepAnchor D F a) (stepAnchor_mem D F a).1)
abbrev StepRightGroup := FundamentalGroup (StepRight D F a) (stepRightBase D F a)

abbrev childJoint := childTorusIn D a (markedAnchor D a)
abbrev ChildGroup := FundamentalGroup ↥(branchSet Q 2 a) (childJoint D a)

def stepChildHomotopyEquiv : StepRight D F a ≃ₕ ↥(branchSet Q 2 a) :=
  (AdjunctionGroupGeneration.nestedHomeomorph
    (subset_union_right : childOpen D a ⊆ stepSpace D F a)).toHomotopyEquiv.trans
      (childRetraction D a).homotopyEquiv

theorem stepChildHomotopyEquiv_base :
    stepChildHomotopyEquiv D F a (stepRightBase D F a) = childJoint D a :=
  (childRetraction D a).retract_inclusion (childJoint D a)

def actualChildFactor : StepRightGroup D F a ≃* ChildGroup D a :=
  fundamentalGroupMulEquivOfHomotopyEquiv (stepChildHomotopyEquiv D F a) (stepRightBase D F a)
    (childJoint D a) (stepChildHomotopyEquiv_base D F a)

theorem actualChildFactor_map :
    (actualChildFactor D F a).toMonoidHom =
      FundamentalGroup.mapOfEq (stepChildHomotopyEquiv D F a).toFun
        (stepChildHomotopyEquiv_base D F a) := rfl

abbrev StepLeftQuotient := LeftQuotient (stepLeftArrow D F a).hom
abbrev StepWords := QuotientWords (stepLeftArrow D F a).hom (ChildGroup D a)

variable (ha : a ∉ F)

/-- The pushout at the marked joint reads into the left quotient and the
fundamental group of the literal original child branch. -/
def actualStepQuotientIso : GrpCat.of (StepGroup D F a) ≅ GrpCat.of (StepWords D F a) :=
  quotientFreeProductIso (stepLeftArrow D F a).hom (stepRightArrow D F a).hom
    (stepLeftAmbient D F a).hom (stepRightAmbient D F a).hom (portPushout D F a ha)
    (stepRightArrow_eq_one D F a ha) (actualChildFactor D F a)

def actualStepQuotientEquiv : StepGroup D F a ≃* StepWords D F a :=
  (actualStepQuotientIso D F a ha).groupIsoToMulEquiv

theorem actualStepQuotient_left (x : StepLeftGroup D F a) :
    actualStepQuotientEquiv D F a ha ((stepLeftAmbient D F a).hom x) =
      leftQuotientWord (C := ChildGroup D a) (stepLeftArrow D F a).hom x := by
  have h := quotientWordRead_left (stepLeftArrow D F a).hom (stepRightArrow D F a).hom
    (stepLeftAmbient D F a).hom (stepRightAmbient D F a).hom (portPushout D F a ha)
    (stepRightArrow_eq_one D F a ha) (actualChildFactor D F a)
  exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom h) x

theorem actualStepQuotient_right (x : StepRightGroup D F a) :
    actualStepQuotientEquiv D F a ha ((stepRightAmbient D F a).hom x) =
      rightQuotientWord (stepLeftArrow D F a).hom (actualChildFactor D F a) x := by
  have h := quotientWordRead_right (stepLeftArrow D F a).hom (stepRightArrow D F a).hom
    (stepLeftAmbient D F a).hom (stepRightAmbient D F a).hom (portPushout D F a ha)
    (stepRightArrow_eq_one D F a ha) (actualChildFactor D F a)
  exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom h) x

private def wordToLeftFactor : ∀ b, QuotientFactors (stepLeftArrow D F a).hom (ChildGroup D a) b →*
    StepLeftQuotient D F a
  | false => MonoidHom.id _
  | true => 1

def actualStepLeftProjection : StepGroup D F a →* StepLeftQuotient D F a :=
  (Monoid.CoprodI.lift (wordToLeftFactor D F a)).comp (actualStepQuotientEquiv D F a ha).toMonoidHom

theorem actualStepLeftProjection_left (x : StepLeftGroup D F a) :
    actualStepLeftProjection D F a ha ((stepLeftAmbient D F a).hom x) =
      QuotientGroup.mk' (Subgroup.normalClosure (range (stepLeftArrow D F a).hom)) x := by
  change (Monoid.CoprodI.lift (wordToLeftFactor D F a))
    (actualStepQuotientEquiv D F a ha ((stepLeftAmbient D F a).hom x)) = _
  rw [actualStepQuotient_left]
  unfold leftQuotientWord
  rw [MonoidHom.comp_apply, Monoid.CoprodI.lift_of]
  rfl

theorem actualStepLeftProjection_right (x : StepRightGroup D F a) :
    actualStepLeftProjection D F a ha ((stepRightAmbient D F a).hom x) = 1 := by
  change (Monoid.CoprodI.lift (wordToLeftFactor D F a))
    (actualStepQuotientEquiv D F a ha ((stepRightAmbient D F a).hom x)) = _
  rw [actualStepQuotient_right]
  unfold rightQuotientWord
  rw [MonoidHom.comp_apply, Monoid.CoprodI.lift_of]
  rfl

/-- Read step words back in the original complement at its fixed based point,
using the existing roof read and its original common whisker. -/
def wordsToOriginal (K : B7UpperAccess.Input Q) (E : Radii (fromUpperInput K))
    (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) (ha : a ∉ F) :
    StepWords E F a →* FundamentalGroup (B7Roof.X K.G) (B7UpperAccess.actualWitness K).base :=
  ((ambientToJointPi1 K E F a).symm.toMonoidHom).comp
    ((FundamentalGroup.map (subsetMap (step_subset E F a)) (stepAnchor E F a)).comp
      (actualStepQuotientEquiv E F a ha).symm.toMonoidHom)

theorem wordsToOriginal_right (K : B7UpperAccess.Input Q) (E : Radii (fromUpperInput K))
    (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) (ha : a ∉ F) (x : StepRightGroup E F a) :
    wordsToOriginal K E F a ha (rightQuotientWord (stepLeftArrow E F a).hom (actualChildFactor E F a) x) =
      (ambientToJointPi1 K E F a).symm
        ((FundamentalGroup.map (subsetMap (step_subset E F a)) (stepAnchor E F a))
          ((stepRightAmbient E F a).hom x)) := by
  rw [← actualStepQuotient_right E F a ha x]
  simp only [wordsToOriginal, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]

end Poincare4D.B7RoofCover
