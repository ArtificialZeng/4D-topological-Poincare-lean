import Poincare4D.CocoreStandardAttachment
import Poincare4D.StandardJoiningCylinder
import Poincare4D.DumbbellSphere

/-! The actual two co-core feet and whole joining tube form a closed D3.
The quotient comparison preserves the entire original transverse disk.
This is an intrinsic ball identification, not ambient standardness. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutDumbbell
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology ActualParentKirbyBridge

/-- Normalize the entire actual feet with the proved whole attaching-disk values. -/
def standardFeet (negative:Bool) :
    Feet ≃ₜ StandardJoiningCylinder.Feet (CutGeneratorLift.NormalDisk negative) :=
  (Homeomorph.refl Bool).prodCongr (CocoreStandardAttachment.normalized negative)

theorem standardFeet_attachment (negative:Bool) (a:Ends negative) :
    standardFeet negative (footAttachment negative a) =
      StandardJoiningCylinder.footAttachment (CutGeneratorLift.NormalDisk negative) a := by
  apply Prod.ext
  · rfl
  · exact CocoreStandardAttachment.normalized_disk negative a.2

def standardSum (negative:Bool) :
    (Cylinder negative ⊕ Feet) ≃ₜ
      (StandardJoiningCylinder.Cylinder (CutGeneratorLift.NormalDisk negative) ⊕
        StandardJoiningCylinder.Feet (CutGeneratorLift.NormalDisk negative)) :=
  (Homeomorph.refl (Cylinder negative)).sumCongr (standardFeet negative)

def cylinderRepresentative (negative:Bool) :
    C(Cylinder negative ⊕ Feet,
      StandardJoiningCylinder.LongCylinder (CutGeneratorLift.NormalDisk negative)) :=
  ⟨fun x => StandardJoiningCylinder.representative (CutGeneratorLift.NormalDisk negative)
      (standardSum negative x),
    (StandardJoiningCylinder.representative _).continuous.comp (standardSum negative).continuous⟩

theorem surjective_cylinderRepresentative (negative:Bool) :
    Function.Surjective (cylinderRepresentative negative) :=
  (StandardJoiningCylinder.surjective_representative _).comp (standardSum negative).surjective

theorem isQuotientMap_cylinderRepresentative (negative:Bool) :
    IsQuotientMap (cylinderRepresentative negative) :=
  IsQuotientMap.of_surjective_continuous (surjective_cylinderRepresentative negative)
    (cylinderRepresentative negative).continuous

theorem injective_cylinderRepresentative_tube (negative:Bool) :
    Function.Injective (fun x:Cylinder negative => cylinderRepresentative negative (Sum.inl x)) :=
  StandardJoiningCylinder.injective_tubeMap _

theorem injective_cylinderRepresentative_feet (negative:Bool) :
    Function.Injective (fun x:Feet => cylinderRepresentative negative (Sum.inr x)) :=
  (StandardJoiningCylinder.injective_feetMap _).comp (standardFeet negative).injective

/-- The complete actual quotient fibers agree with the standard cylinder
fibers because the whole original attaching disk is preserved pointwise. -/
theorem cylinderRepresentative_cross_iff (negative:Bool) (x:Cylinder negative) (y:Feet) :
    cylinderRepresentative negative (Sum.inl x) = cylinderRepresentative negative (Sum.inr y) ↔
      ∃a:Ends negative, endInclusion negative a=x ∧ footAttachment negative a=y := by
  change StandardJoiningCylinder.tubeMap _ x =
    StandardJoiningCylinder.feetMap _ (standardFeet negative y) ↔ _
  rw [StandardJoiningCylinder.tube_eq_feet_iff]
  constructor
  · rintro ⟨a,ha,hb⟩
    refine ⟨a,ha,(standardFeet negative).injective ?_⟩
    exact (standardFeet_attachment negative a).trans hb
  · rintro ⟨a,ha,hb⟩
    refine ⟨a,ha,?_⟩
    exact (standardFeet_attachment negative a).symm.trans (congrArg (standardFeet negative) hb)

/-- Homeomorphism of the actual complete joining adjunction to the long cylinder. -/
def cylinderHomeomorph (negative:Bool) : JoiningSpace negative ≃ₜ
    StandardJoiningCylinder.LongCylinder (CutGeneratorLift.NormalDisk negative) :=
  adjunctionHomeomorphOfFibers (endInclusion negative) (footAttachment negative)
    (cylinderRepresentative negative) (isQuotientMap_cylinderRepresentative negative)
    (injective_cylinderRepresentative_tube negative) (injective_cylinderRepresentative_feet negative)
    (cylinderRepresentative_cross_iff negative)

@[simp] theorem cylinderHomeomorph_tube (negative:Bool) (x:Cylinder negative) :
    cylinderHomeomorph negative
      (adjunctionCell (endInclusion negative) (footAttachment negative) x) =
        StandardJoiningCylinder.tubeMap _ x := rfl

@[simp] theorem cylinderHomeomorph_feet (negative:Bool) (x:Feet) :
    cylinderHomeomorph negative
      (adjunctionLower (i:=endInclusion negative) (footAttachment negative) x) =
        StandardJoiningCylinder.feetMap _ (standardFeet negative x) := rfl

/-- The actual complete joining adjunction is a Euclidean closed three-ball. -/
def ballHomeomorph (negative:Bool) :
    JoiningSpace negative ≃ₜ closedBall (0:CocoreBall.E3) 1 :=
  (cylinderHomeomorph negative).trans
    (CocoreCylinderCoordinates.longCylinderBall (ExplicitPeriodicTube.radius_pos negative))

theorem ballHomeomorph_tube (negative:Bool) (x:Cylinder negative) :
    ballHomeomorph negative
      (adjunctionCell (endInclusion negative) (footAttachment negative) x) =
        CocoreCylinderCoordinates.longCylinderBall (ExplicitPeriodicTube.radius_pos negative)
          (StandardJoiningCylinder.tubeMap _ x) := rfl

theorem ballHomeomorph_feet (negative:Bool) (x:Feet) :
    ballHomeomorph negative
      (adjunctionLower (i:=endInclusion negative) (footAttachment negative) x) =
        CocoreCylinderCoordinates.longCylinderBall (ExplicitPeriodicTube.radius_pos negative)
          (StandardJoiningCylinder.feetMap _ (standardFeet negative x)) := rfl

/-- The actual geometric union with its full subspace topology is the same D3. -/
def dumbbellBall (negative:Bool) :
    dumbbellSet negative ≃ₜ closedBall (0:CocoreBall.E3) 1 :=
  (homeomorph negative).symm.trans (ballHomeomorph negative)

/-- This parameterizes the original embedded union in the same S3. -/
def sphereBall (negative:Bool) :
    C(closedBall (0:CocoreBall.E3) 1,sphere (0:CutParentBall.E4) 1) :=
  (sphereInclusion negative).comp
    ⟨(ballHomeomorph negative).symm,(ballHomeomorph negative).symm.continuous⟩

theorem isClosedEmbedding_sphereBall (negative:Bool) : IsClosedEmbedding (sphereBall negative) :=
  (isClosedEmbedding_sphereInclusion negative).comp (ballHomeomorph negative).symm.isClosedEmbedding

theorem range_sphereBall (negative:Bool) :
    range (sphereBall negative) = range (sphereInclusion negative) := by
  change range (sphereInclusion negative ∘ (ballHomeomorph negative).symm) = _
  rw [range_comp,(ballHomeomorph negative).symm.surjective.range_eq,image_univ]

theorem sphereBall_tube (negative:Bool) (x:Cylinder negative) :
    sphereBall negative (ballHomeomorph negative
      (adjunctionCell (endInclusion negative) (footAttachment negative) x)) =
        CutTubeBoundary.sphereTube negative x := by
  change sphereInclusion negative ((ballHomeomorph negative).symm (ballHomeomorph negative _)) = _
  rw [Homeomorph.symm_apply_apply,sphereInclusion_tube]

theorem sphereBall_feet (negative b:Bool) (p:Cocore) :
    sphereBall negative (ballHomeomorph negative
      (adjunctionLower (i:=endInclusion negative) (footAttachment negative) (b,p))) =
        CutParentCocore.sphereCocore negative b p := by
  change sphereInclusion negative ((ballHomeomorph negative).symm (ballHomeomorph negative _)) = _
  rw [Homeomorph.symm_apply_apply,sphereInclusion_feet]

end Poincare4D.CutDumbbell
