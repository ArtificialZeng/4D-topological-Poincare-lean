import TwoBlockSeamCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTwoBlockSeamNeighborhood
open Set Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold.Attachment
open ActualTwoBlockRelativeCollapse ActualCorrectedChildCollar ActualParentPortCollar
open CoreFramedTubeBridge GlobalSelfPlumbing
variable {n m : ℕ} (sign : Fin n → Bool) (childSign : Fin m → Bool) (k : Fin n)

abbrev InteriorBase (m : ℕ) := {a : FiniteKinkPorts.OuterTorus m | ‖(a.2:Plane)‖<normalRadius}
def forgetBase (m : ℕ) : C(InteriorBase m × I,FiniteKinkPorts.OuterTorus m × I) :=
  ⟨fun p=>(p.1.val,p.2),(continuous_subtype_val.comp continuous_fst).prodMk continuous_snd⟩
def interiorChildLeg := (childLeg sign childSign k).comp (forgetBase m)
def interiorParentLeg := (parentLeg sign childSign k).comp (forgetBase m)

theorem interior_legs_zero (a : InteriorBase m) :
    (interiorChildLeg sign childSign k (a,0):TwoBlock sign childSign k)=
    (interiorParentLeg sign childSign k (a,0):TwoBlock sign childSign k) :=
  legs_zero sign childSign k a.val

def interiorSeamMap : C(TwoSidedCollarGlue.Domain (InteriorBase m),TwoBlock sign childSign k) :=
  TwoSidedCollarGlue.glue (interiorChildLeg sign childSign k) (interiorParentLeg sign childSign k)
    (interior_legs_zero sign childSign k)

theorem interiorChild_initial_image :
    interiorChildLeg sign childSign k '' TwoSidedCollarGlue.initial (InteriorBase m)=
    childHomeo sign childSign k '' (correctedCollar childSign '' strictStrip m) := by
  ext x
  constructor
  · rintro ⟨⟨a,t⟩,ht,rfl⟩
    exact ⟨correctedCollar childSign (a.val,t),⟨(a.val,t),⟨a.property,ht⟩,rfl⟩,rfl⟩
  · rintro ⟨_,⟨⟨a,t⟩,⟨ha,ht⟩,rfl⟩,rfl⟩
    exact ⟨(⟨a,ha⟩,t),ht,rfl⟩

theorem interiorParent_initial_image :
    interiorParentLeg sign childSign k '' TwoSidedCollarGlue.initial (InteriorBase m)=
    parentHomeo sign childSign k '' (parentCollar sign m k '' strictStrip m) := by
  ext x
  constructor
  · rintro ⟨⟨a,t⟩,ht,rfl⟩
    exact ⟨parentCollar sign m k (a.val,t),⟨(a.val,t),⟨a.property,ht⟩,rfl⟩,rfl⟩
  · rintro ⟨_,⟨⟨a,t⟩,⟨ha,ht⟩,rfl⟩,rfl⟩
    exact ⟨(⟨a,ha⟩,t),ht,rfl⟩

theorem interiorSeamMap_eq (p : TwoSidedCollarGlue.Domain (InteriorBase m)) :
    interiorSeamMap sign childSign k p = seamMap sign childSign k (p.1.val,p.2) := by
  rcases le_total 0 (p.2:ℝ) with hp | hp
  · exact (TwoSidedCollarGlue.glue_nonneg _ _ _ p hp).trans
      (TwoSidedCollarGlue.glue_nonneg (childLeg sign childSign k) (parentLeg sign childSign k) (legs_zero sign childSign k) (p.1.val,p.2) hp).symm
  · exact (TwoSidedCollarGlue.glue_nonpos _ _ _ p hp).trans
      (TwoSidedCollarGlue.glue_nonpos (childLeg sign childSign k) (parentLeg sign childSign k) (legs_zero sign childSign k) (p.1.val,p.2) hp).symm

theorem interiorSeam_image :
    interiorSeamMap sign childSign k '' TwoSidedCollarGlue.middle (InteriorBase m)=
    seamMap sign childSign k '' strictMiddle m := by
  ext x
  constructor
  · rintro ⟨⟨a,t⟩,ht,rfl⟩
    exact ⟨(a.val,t),⟨a.property,ht⟩,(interiorSeamMap_eq sign childSign k (a,t)).symm⟩
  · rintro ⟨⟨a,t⟩,⟨ha,ht⟩,rfl⟩
    exact ⟨(⟨a,ha⟩,t),ht,interiorSeamMap_eq sign childSign k (⟨a,ha⟩,t)⟩

theorem isOpen_seamMap_strict_image : IsOpen (seamMap sign childSign k '' strictMiddle m) := by
  rw [← interiorSeam_image]
  apply TwoSidedCollarGlue.isOpen_image_middle
    (childEmbedding sign childSign k).isClosed_range
    (parentEmbedding sign childSign k).isClosed_range
    (adjunction_inclusions_cover _ _)
    (interiorChildLeg sign childSign k) (interiorParentLeg sign childSign k)
    (interior_legs_zero sign childSign k)
  · intro p
    exact child_cross sign childSign k (p.1.val,p.2)
  · intro p
    exact parent_cross sign childSign k (p.1.val,p.2)
  · rw [interiorChild_initial_image]
    exact (childHomeo sign childSign k).isOpenMap _ (isOpen_corrected_strict_image childSign)
  · rw [interiorParent_initial_image]
    exact (parentHomeo sign childSign k).isOpenMap _ (isOpen_parentCollar_strip sign m k 1)

#print axioms isOpen_seamMap_strict_image
end Poincare4D.ActualTwoBlockSeamNeighborhood
