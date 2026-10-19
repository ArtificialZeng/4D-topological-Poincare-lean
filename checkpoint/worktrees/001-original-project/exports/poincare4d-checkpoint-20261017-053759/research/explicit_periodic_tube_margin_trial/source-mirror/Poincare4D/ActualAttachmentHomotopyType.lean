import Poincare4D.ActualAttachmentCylinderComparison
import Poincare4D.AttachingMarkHomotopy
import Poincare4D.DoubleCylinderHomotopyEquiv

/-! Homotopy type of the actual compact plumbing attachment. The child
inclusion itself is a homotopy equivalence: no cofibration, relative
homotopy, or pushout-invariance hypothesis is supplied by the user. -/

noncomputable section

set_option synthInstance.maxSize 1024

namespace Poincare4D.ActualAttachmentHomotopyType

open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing

def collarRescalingEquiv (childNegative : Bool) : Space childNegative ≃ₕ Space childNegative :=
  (MappingCylinderHomotopy.originalEquiv
    (ChildOuterCollarAbsorption.outerMap childNegative)).symm.trans
      (ChildOuterCollarAbsorption.absorption childNegative).toHomotopyEquiv

def throughCylinder (parentNegative childNegative : Bool) :
    Space childNegative ≃ₕ ActualPlumbingAttachment.Next parentNegative childNegative :=
  (DoubleCylinderHomotopyEquiv.childEquiv
    (ChildOuterCollarAbsorption.outerMap childNegative)
    (AttachingMarkHomotopy.attachingHomotopyEquiv parentNegative)
    (ActualPlumbingAttachment.isClosedEmbedding_attachingMap parentNegative)).trans
      (ActualAttachmentCylinderComparison.comparison parentNegative childNegative).toHomotopyEquiv

theorem throughCylinder_apply (parentNegative childNegative : Bool) (b : Space childNegative) :
    throughCylinder parentNegative childNegative b =
      ActualPlumbingAttachment.childInclusion parentNegative childNegative
        (collarRescalingEquiv childNegative b) := by
  exact ActualAttachmentCylinderComparison.comparison_child parentNegative childNegative
    (mappingCylinderOriginal (ChildOuterCollarAbsorption.outerMap childNegative) b)

def candidate (parentNegative childNegative : Bool) :
    Space childNegative ≃ₕ ActualPlumbingAttachment.Next parentNegative childNegative :=
  (collarRescalingEquiv childNegative).symm.trans (throughCylinder parentNegative childNegative)

theorem candidate_homotopic_child (parentNegative childNegative : Bool) :
    (candidate parentNegative childNegative).toFun.Homotopic
      (ActualPlumbingAttachment.childInclusion parentNegative childNegative) := by
  let a := collarRescalingEquiv childNegative
  let f := ActualPlumbingAttachment.childInclusion parentNegative childNegative
  have he : (candidate parentNegative childNegative).toFun = f.comp (a.toFun.comp a.invFun) := by
    ext x
    exact throughCylinder_apply parentNegative childNegative (a.invFun x)
  rw [he]
  have h := (ContinuousMap.Homotopic.refl f).comp a.right_inv
  simpa only [ContinuousMap.comp_id] using h

/-- Its forward map is exactly the actual original child inclusion. -/
def childEquiv (parentNegative childNegative : Bool) :
    Space childNegative ≃ₕ ActualPlumbingAttachment.Next parentNegative childNegative := by
  let e := candidate parentNegative childNegative
  have h := (candidate_homotopic_child parentNegative childNegative).symm
  exact {
    toFun := ActualPlumbingAttachment.childInclusion parentNegative childNegative
    invFun := e.invFun
    left_inv := ((ContinuousMap.Homotopic.refl e.invFun).comp h).trans e.left_inv
    right_inv := (h.comp (ContinuousMap.Homotopic.refl e.invFun)).trans e.right_inv }

theorem childEquiv_apply (parentNegative childNegative : Bool) (b : Space childNegative) :
    childEquiv parentNegative childNegative b =
      ActualPlumbingAttachment.childInclusion parentNegative childNegative b := rfl

/-- The actual new child core generates the whole actual attached space. -/
def coreCircleEquiv (parentNegative childNegative : Bool) :
    loopCircle ≃ₕ ActualPlumbingAttachment.Next parentNegative childNegative :=
  (BoundaryPeriodicGenerator.coreCircleHomotopyEquiv childNegative).trans
    (childEquiv parentNegative childNegative)

theorem coreCircleEquiv_apply (parentNegative childNegative : Bool) (z : loopCircle) :
    coreCircleEquiv parentNegative childNegative z =
      ActualPlumbingAttachment.childInclusion parentNegative childNegative
        (BoundaryPeriodicGenerator.spaceCircle childNegative z) := rfl

end Poincare4D.ActualAttachmentHomotopyType
