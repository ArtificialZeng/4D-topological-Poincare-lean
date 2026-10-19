import Poincare4D.PolarModelCoordinates
import Poincare4D.RestrictedAdjunctionCoordinates

/-! Actual attaching-edge neighborhoods. The same explicitly marked polar
adjunction is an open subspace of both the actual attachment and EdgeFour.
Both open embeddings follow from the proved geometric trace liftings. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualAttachmentEdge

open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing BoundaryPhaseCoordinates PlumbingCorner
open AttachmentManifoldRoute (EdgeFour)

abbrev PolarAdjunction (negative : Bool) (c d : ℝ) :=
  AdjunctionSpace cornerTrace (smallParentTrace negative c d)

def toActual (parentNegative childNegative : Bool) (c d : ℝ) :
    PolarAdjunction parentNegative c d → ActualPlumbingAttachment.Next parentNegative childNegative :=
  RestrictedAdjunctionCoordinates.map (outerMark childNegative)
    (ActualPlumbingAttachment.attachingMap parentNegative) cornerTrace
    (smallParentTrace parentNegative c d) (polarMark c d)
    (outerCornerMap childNegative c d) (smallParentCoordinates parentNegative c d)
    (outerCorner_trace childNegative c d) (smallParentCoordinates_trace parentNegative c d)

theorem isOpenEmbedding_toActual (parentNegative childNegative : Bool) (c d : ℝ) :
    IsOpenEmbedding (toActual parentNegative childNegative c d) :=
  RestrictedAdjunctionCoordinates.isOpenEmbedding_map (outerMark childNegative)
    (ActualPlumbingAttachment.attachingMap parentNegative) cornerTrace
    (smallParentTrace parentNegative c d) (polarMark c d)
    (outerCornerMap childNegative c d) (smallParentCoordinates parentNegative c d)
    (isOpenEmbedding_outerCornerMap childNegative c d)
    (isOpenEmbedding_smallParentCoordinates parentNegative c d)
    (outerCorner_trace childNegative c d) (smallParentCoordinates_trace parentNegative c d)
    (isClosedEmbedding_outerMark childNegative).injective
    (ActualPlumbingAttachment.isClosedEmbedding_attachingMap parentNegative).injective
    (lift_child_trace childNegative c d) (lift_parent_trace parentNegative c d)

def toModel (negative : Bool) (c d : ℝ) : PolarAdjunction negative c d → EdgeFour :=
  RestrictedAdjunctionCoordinates.map modelChild modelParent cornerTrace (smallParentTrace negative c d)
    modelMark childModelCoordinates (parentModelCoordinates negative c d)
    childModelCoordinates_trace (parentModelCoordinates_trace negative c d)

theorem isOpenEmbedding_toModel (negative : Bool) (c d : ℝ) :
    IsOpenEmbedding (toModel negative c d) :=
  RestrictedAdjunctionCoordinates.isOpenEmbedding_map modelChild modelParent cornerTrace
    (smallParentTrace negative c d) modelMark childModelCoordinates (parentModelCoordinates negative c d)
    isOpenEmbedding_childModelCoordinates (isOpenEmbedding_parentModelCoordinates negative c d)
    childModelCoordinates_trace (parentModelCoordinates_trace negative c d)
    injective_modelChild injective_modelParent lift_model_child_trace (lift_model_parent_trace negative c d)

def actualNeighborhood (parentNegative childNegative : Bool) (c d : ℝ) :=
  range (toActual parentNegative childNegative c d)

def modelDomain (negative : Bool) (c d : ℝ) := range (toModel negative c d)

theorem isOpen_actualNeighborhood (parentNegative childNegative : Bool) (c d : ℝ) :
    IsOpen (actualNeighborhood parentNegative childNegative c d) :=
  (isOpenEmbedding_toActual parentNegative childNegative c d).isOpen_range

theorem isOpen_modelDomain (negative : Bool) (c d : ℝ) : IsOpen (modelDomain negative c d) :=
  (isOpenEmbedding_toModel negative c d).isOpen_range

def actualRangeHomeomorph (parentNegative childNegative : Bool) (c d : ℝ) :
    PolarAdjunction parentNegative c d ≃ₜ actualNeighborhood parentNegative childNegative c d :=
  (isOpenEmbedding_toActual parentNegative childNegative c d).isEmbedding.toHomeomorph

def modelRangeHomeomorph (negative : Bool) (c d : ℝ) :
    PolarAdjunction negative c d ≃ₜ modelDomain negative c d :=
  (isOpenEmbedding_toModel negative c d).isEmbedding.toHomeomorph

/-- A genuine open local domain in the proved EdgeFour model is homeomorphic
to an actual open subset of the ordinary plumbing attachment. -/
def edgeNeighborhoodHomeomorph (parentNegative childNegative : Bool) (c d : ℝ) :
    modelDomain parentNegative c d ≃ₜ actualNeighborhood parentNegative childNegative c d :=
  (modelRangeHomeomorph parentNegative c d).symm.trans
    (actualRangeHomeomorph parentNegative childNegative c d)

def edgeChart (parentNegative childNegative : Bool) (c d : ℝ) :
    modelDomain parentNegative c d → ActualPlumbingAttachment.Next parentNegative childNegative :=
  Subtype.val ∘ edgeNeighborhoodHomeomorph parentNegative childNegative c d

theorem isOpenEmbedding_edgeChart (parentNegative childNegative : Bool) (c d : ℝ) :
    IsOpenEmbedding (edgeChart parentNegative childNegative c d) :=
  (isOpen_actualNeighborhood parentNegative childNegative c d).isOpenEmbedding_subtypeVal.comp
    (edgeNeighborhoodHomeomorph parentNegative childNegative c d).isOpenEmbedding

theorem edgeChart_model (parentNegative childNegative : Bool) (c d : ℝ)
    (q : PolarAdjunction parentNegative c d) :
    edgeChart parentNegative childNegative c d (modelRangeHomeomorph parentNegative c d q) =
      toActual parentNegative childNegative c d q := by
  change ((actualRangeHomeomorph parentNegative childNegative c d)
    ((modelRangeHomeomorph parentNegative c d).symm
      (modelRangeHomeomorph parentNegative c d q)) : ActualPlumbingAttachment.Next parentNegative childNegative) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- Full preimage in both actual source pieces, for every open subdomain
as well as the whole neighborhood. This also verifies saturation. -/
theorem preimage_actual_image (parentNegative childNegative : Bool) (c d : ℝ)
    (S : Set (PolarAdjunction parentNegative c d)) :
    adjunctionMk (outerMark childNegative) (ActualPlumbingAttachment.attachingMap parentNegative) ⁻¹'
      (toActual parentNegative childNegative c d '' S) =
    Sum.map (outerCornerMap childNegative c d) (smallParentCoordinates parentNegative c d) ''
      (adjunctionMk cornerTrace (smallParentTrace parentNegative c d) ⁻¹' S) :=
  RestrictedAdjunctionCoordinates.preimage_image (outerMark childNegative)
    (ActualPlumbingAttachment.attachingMap parentNegative) cornerTrace
    (smallParentTrace parentNegative c d) (polarMark c d)
    (outerCornerMap childNegative c d) (smallParentCoordinates parentNegative c d)
    (outerCorner_trace childNegative c d) (smallParentCoordinates_trace parentNegative c d)
    (isClosedEmbedding_outerMark childNegative).injective
    (ActualPlumbingAttachment.isClosedEmbedding_attachingMap parentNegative).injective
    (lift_child_trace childNegative c d) (lift_parent_trace parentNegative c d) S

theorem polar_mark_mem_actualNeighborhood (parentNegative childNegative : Bool) (c d : ℝ) (a : PolarTrace) :
    ActualPlumbingAttachment.childInclusion parentNegative childNegative
      (outerMark childNegative (polarMark c d a)) ∈ actualNeighborhood parentNegative childNegative c d := by
  refine ⟨adjunctionCell cornerTrace (smallParentTrace parentNegative c d) (cornerTrace a),?_⟩
  change ActualPlumbingAttachment.childInclusion parentNegative childNegative
    (outerCornerMap childNegative c d (cornerTrace a)) = _
  rw [outerCorner_trace]

theorem exists_polarMark_at_edge (a : OuterTorus) (ha : ‖(a.2:Plane)‖=normalRadius) :
    ∃ c d : ℝ, ∃ b : PolarTrace, polarMark c d b = a := by
  obtain ⟨c,hc⟩ := exists_radiusWindow_center 3 (by norm_num) a.1
  let w : sphere (0:Plane) normalRadius := ⟨a.2,mem_sphere_zero_iff_norm.mpr ha⟩
  obtain ⟨d,hd⟩ := exists_radiusWindow_center normalRadius (by norm_num) w
  let b : PolarTrace := (zeroAngle,(⟨0,le_rfl,by norm_num⟩,zeroAngle))
  refine ⟨c,d,b,Prod.ext hc ?_⟩
  apply Subtype.ext
  have hv := congrArg (fun z : sphere (0:Plane) normalRadius => (z:Plane)) hd
  change (normalRadius-(0:ℝ)) • (phaseWindow d zeroAngle:Plane) = (a.2:Plane)
  simpa only [sub_zero,radiusWindow_coe,phaseWindow_coe,w] using hv

/-- Every actual attaching-edge point is in one of the proved open local
domains. No point coverage or chart on the attachment is an input. -/
theorem exists_edgeChart_at_edge (parentNegative childNegative : Bool) (a : OuterTorus)
    (ha : ‖(a.2:Plane)‖=normalRadius) :
    ∃ c d : ℝ, ∃ z : modelDomain parentNegative c d,
      edgeChart parentNegative childNegative c d z =
        ActualPlumbingAttachment.childInclusion parentNegative childNegative (outerMark childNegative a) := by
  obtain ⟨c,d,b,hb⟩ := exists_polarMark_at_edge a ha
  let q : PolarAdjunction parentNegative c d :=
    adjunctionCell cornerTrace (smallParentTrace parentNegative c d) (cornerTrace b)
  refine ⟨c,d,modelRangeHomeomorph parentNegative c d q,?_⟩
  rw [edgeChart_model]
  change ActualPlumbingAttachment.childInclusion parentNegative childNegative
    (outerCornerMap childNegative c d (cornerTrace b)) = _
  rw [outerCorner_trace,hb]

end Poincare4D.ActualAttachmentEdge
