import Submission.P4D.Port436
import Submission.P4D.Poincare4D.GlobalPlumbingCollar
import Submission.P4D.DifferentialGeometry.Topology.Collar.Attachment

noncomputable section

/-! The actual child outer collar absorbs an actual mapping cylinder. The
free cylinder end is identified pointwise with the actual original outer
mark. This is a concrete relative homeomorphism, not an assumed homotopy
extension or pushout-invariance property. -/

noncomputable section

namespace Poincare4D.ChildOuterCollarAbsorption

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing

def outerMap (negative : Bool) : C(OuterTorus, Space negative) :=
  ⟨outerMark negative, (isClosedEmbedding_outerMark negative).continuous⟩

def productCollar (negative : Bool) : C(OuterTorus × Icc (0:ℝ) 1, Space negative) :=
  ⟨GlobalPlumbingCollar.collar negative, (GlobalPlumbingCollar.isClosedEmbedding_collar negative).continuous⟩

theorem image_initial_strip (negative : Bool) :
    productCollar negative '' {p | (p.2:ℝ) < 1} = GlobalPlumbingCollar.outerNeighborhood negative := by
  ext x
  constructor
  · rintro ⟨⟨p,t⟩,ht,rfl⟩
    change (t:ℝ) < 1 at ht
    refine ⟨GlobalPlumbingCollar.collarOutside (p,t),?_,rfl⟩
    change 2 < ‖GlobalPlumbingCollar.collarBase p.1 t‖
    rw [GlobalPlumbingCollar.norm_collarBase]
    linarith
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨p,hp⟩ := GlobalPlumbingCollar.outerOpen_subset_range_collarOutside hq
    refine ⟨p,?_,congrArg (outsideInclusion negative) hp⟩
    have hn := congrArg (fun q : Outside => ‖(q.1:Plane)‖) hp
    change ‖GlobalPlumbingCollar.collarBase p.1.1 p.2‖ = ‖(q.1:Plane)‖ at hn
    rw [GlobalPlumbingCollar.norm_collarBase] at hn
    change 2 < ‖(q.1:Plane)‖ at hq
    change (p.2:ℝ) < 1
    linarith

theorem isOpen_image_initial_strip (negative : Bool) :
    IsOpen (productCollar negative '' {p | (p.2:ℝ) < 1}) := by
  rw [image_initial_strip]
  exact GlobalPlumbingCollar.isOpen_outerNeighborhood negative

theorem exists_absorption (negative : Bool) :
    ∃ h : MappingCylinder (outerMap negative) ≃ₜ Space negative,
      ∀ p : OuterTorus, h (mappingCylinderProduct (outerMap negative) (p,1)) = outerMark negative p := by
  obtain ⟨h,_,hp⟩ := Collar.exists_attachment_homeomorph (outerMap negative)
    (ε:=1) (δ:=1) (a:=1/4) (by norm_num) (by norm_num) le_rfl
    (productCollar negative) (GlobalPlumbingCollar.isClosedEmbedding_collar negative).isEmbedding
    (GlobalPlumbingCollar.collar_zero negative) (isOpen_image_initial_strip negative)
  refine ⟨h,fun p => ?_⟩
  rw [hp]
  change GlobalPlumbingCollar.collar negative (p,⟨(1/4:ℝ)*(1-1),_⟩) = outerMark negative p
  convert GlobalPlumbingCollar.collar_zero negative p using 1
  norm_num

def absorption (negative : Bool) : MappingCylinder (outerMap negative) ≃ₜ Space negative :=
  (exists_absorption negative).choose

theorem absorption_free_end (negative : Bool) (p : OuterTorus) :
    absorption negative (mappingCylinderProduct (outerMap negative) (p,1)) = outerMark negative p :=
  (exists_absorption negative).choose_spec p

end Poincare4D.ChildOuterCollarAbsorption
