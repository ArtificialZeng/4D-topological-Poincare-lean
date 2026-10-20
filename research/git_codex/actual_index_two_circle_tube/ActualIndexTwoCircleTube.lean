import ActualAttachingProductNeighborhood
import TubeComplementCoordinates
import DifferentialGeometry.Topology.FundamentalGroup.Sphere

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace

namespace Poincare4D.ActualIndexTwoCircleTube
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ActualMorseLevelSpheres
open CodimThreeCircleComplement

/-- The canonical complex-circle parameter, with only the literal unit-sphere
predicate changed to the existing CellBoundary predicate. -/
def circleCellBoundaryHomeomorph : Circle ≃ₜ CellBoundary 2 :=
  circleSphereOneHomeomorph.trans (Homeomorph.setCongr (by
    ext x
    change dist x 0=1 ↔ ‖x‖=1
    rw [dist_zero_right]))

theorem circleCellBoundaryHomeomorph_apply (z : Circle) :
    (circleCellBoundaryHomeomorph z).val=Complex.orthonormalBasisOneI.repr z.val := rfl

section GenericTube
variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel 5) H} {f : X→ℝ} {c : ℝ}

/-- The original inverse-chart tube region in the original attaching level. -/
def attachingCircleTubeOpen (D : MorseChart 5 2 (by decide) c I f) :
    Opens (AttachingLevel D) :=
  ⟨attachingTubeSet D,isOpen_attachingTubeSet D⟩

theorem attachingCircleTubeOpen_eq (D : MorseChart 5 2 (by decide) c I f) :
    (attachingCircleTubeOpen D : Set (AttachingLevel D))=attachingTubeSet D := rfl

/-- The SAME full original tube, reparametrizing only CellBoundary 2 by Circle.
The normal ball is genuinely three-dimensional, of the original handle radius. -/
def attachingCircleTubeHomeomorph (D : MorseChart 5 2 (by decide) c I f) :
    (Ball3 (handleRadius D) × Circle) ≃ₜ attachingCircleTubeOpen D :=
  ((Homeomorph.refl (Ball3 (handleRadius D))).prodCongr
    circleCellBoundaryHomeomorph).trans (attachingTubeHomeomorph D)

/-- Every point uses the unchanged original attaching-tube map. -/
theorem attachingCircleTubeHomeomorph_apply (D : MorseChart 5 2 (by decide) c I f)
    (w : Ball3 (handleRadius D) × Circle) :
    (attachingCircleTubeHomeomorph D w).val=
      attachingTubeMap D (w.1,circleCellBoundaryHomeomorph w.2) := rfl

/-- In ambient coordinates this is exactly the original handle-tube formula. -/
theorem attachingCircleTubeHomeomorph_ambient (D : MorseChart 5 2 (by decide) c I f)
    (w : Ball3 (handleRadius D) × Circle) :
    (attachingCircleTubeHomeomorph D w).val.val=
      D.χ (attachingModelPoint
        (by decide : 2≤5) (attachingNormalScale D) w.1.val
        (circleCellBoundaryHomeomorph w.2)) := rfl

/-- The zero section is the original attaching sphere at every circle point. -/
theorem attachingCircleTube_zero_section (D : MorseChart 5 2 (by decide) c I f)
    (z : Circle) :
    (attachingCircleTubeHomeomorph D (normalZero (beltNormalRadius_pos D),z)).val=
      attachingSphereAt D (circleCellBoundaryHomeomorph z) :=
  attachingTube_zero_section D (circleCellBoundaryHomeomorph z)

end GenericTube

section ComplementCoordinates
variable {H : Type*} {X : Type} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel 5) H} {f : X→ℝ} {c : ℝ}

/-- Exact compatibility with the generic codimension-three complement API. -/
theorem zeroSection_eq_attachingSphere (D : MorseChart 5 2 (by decide) c I f)
    (z : Circle) :
    zeroSection (beltNormalRadius_pos D) (attachingCircleTubeOpen D)
      (attachingCircleTubeHomeomorph D) z=
      attachingSphereAt D (circleCellBoundaryHomeomorph z) :=
  attachingCircleTube_zero_section D z

/-- Equality with the range of the old attaching-sphere map, not a replacement
circle or a desired zero-section identification supplied as input. -/
theorem circleSet_eq_attachingSphere_range (D : MorseChart 5 2 (by decide) c I f) :
    circleSet (beltNormalRadius_pos D) (attachingCircleTubeOpen D)
      (attachingCircleTubeHomeomorph D)=range (attachingSphereAt D) := by
  ext x
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨circleCellBoundaryHomeomorph z,(zeroSection_eq_attachingSphere D z).symm.trans hz⟩
  · rintro ⟨u,rfl⟩
    obtain ⟨z,rfl⟩ := circleCellBoundaryHomeomorph.surjective u
    exact ⟨z,zeroSection_eq_attachingSphere D z⟩

/-- A full literal index-two tube is constructed from D alone. -/
theorem indexTwo_attaching_circle_full_tube (D : MorseChart 5 2 (by decide) c I f) :
    0<handleRadius D ∧
    (attachingCircleTubeOpen D : Set (AttachingLevel D))=attachingTubeSet D ∧
    (∀w : Ball3 (handleRadius D) × Circle,
      (attachingCircleTubeHomeomorph D w).val=
        attachingTubeMap D (w.1,circleCellBoundaryHomeomorph w.2)) ∧
    (∀z : Circle,zeroSection (beltNormalRadius_pos D) (attachingCircleTubeOpen D)
      (attachingCircleTubeHomeomorph D) z=
        attachingSphereAt D (circleCellBoundaryHomeomorph z)) ∧
    circleSet (beltNormalRadius_pos D) (attachingCircleTubeOpen D)
      (attachingCircleTubeHomeomorph D)=range (attachingSphereAt D) :=
  ⟨beltNormalRadius_pos D,rfl,attachingCircleTubeHomeomorph_apply D,
    zeroSection_eq_attachingSphere D,circleSet_eq_attachingSphere_range D⟩

end ComplementCoordinates
end Poincare4D.ActualIndexTwoCircleTube
