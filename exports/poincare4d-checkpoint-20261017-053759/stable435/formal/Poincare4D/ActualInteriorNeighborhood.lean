import Poincare4D.InteriorModelCoordinates
import Poincare4D.RestrictedAdjunctionCoordinates

/-! Genuine Euclidean neighborhoods at every interior point of the actual
attaching solid torus, including its normal-disk center. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualAttachmentInterior

open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing BoundaryPhaseCoordinates PlumbingCorner
open AttachmentInteriorModel (E3 E4 InteriorFour interiorModel)

abbrev CartesianAdjunction := AdjunctionSpace trace trace

def toActual (parentNegative childNegative : Bool) (c : ℝ) :
    CartesianAdjunction → ActualPlumbingAttachment.Next parentNegative childNegative :=
  RestrictedAdjunctionCoordinates.map (outerMark childNegative)
    (ActualPlumbingAttachment.attachingMap parentNegative) trace trace (mark c)
    (childCoordinates childNegative c) (parentCoordinates parentNegative c)
    (childCoordinates_trace childNegative c) (parentCoordinates_trace parentNegative c)

theorem isOpenEmbedding_toActual (parentNegative childNegative : Bool) (c : ℝ) :
    IsOpenEmbedding (toActual parentNegative childNegative c) :=
  RestrictedAdjunctionCoordinates.isOpenEmbedding_map (outerMark childNegative)
    (ActualPlumbingAttachment.attachingMap parentNegative) trace trace (mark c)
    (childCoordinates childNegative c) (parentCoordinates parentNegative c)
    (isOpenEmbedding_childCoordinates childNegative c) (isOpenEmbedding_parentCoordinates parentNegative c)
    (childCoordinates_trace childNegative c) (parentCoordinates_trace parentNegative c)
    (isClosedEmbedding_outerMark childNegative).injective
    (ActualPlumbingAttachment.isClosedEmbedding_attachingMap parentNegative).injective
    (lift_child_trace childNegative c) (lift_parent_trace parentNegative c)

def toModel : CartesianAdjunction → InteriorFour :=
  RestrictedAdjunctionCoordinates.map modelTrace modelTrace trace trace modelMark
    collarModelCoordinates collarModelCoordinates collarModelCoordinates_trace collarModelCoordinates_trace

theorem isOpenEmbedding_toModel : IsOpenEmbedding toModel :=
  RestrictedAdjunctionCoordinates.isOpenEmbedding_map modelTrace modelTrace trace trace modelMark
    collarModelCoordinates collarModelCoordinates isOpenEmbedding_collarModelCoordinates
    isOpenEmbedding_collarModelCoordinates collarModelCoordinates_trace collarModelCoordinates_trace
    injective_modelTrace injective_modelTrace lift_model_trace lift_model_trace

def toEuclidean : CartesianAdjunction → E4 := interiorModel ∘ toModel

theorem isOpenEmbedding_toEuclidean : IsOpenEmbedding toEuclidean :=
  interiorModel.isOpenEmbedding.comp isOpenEmbedding_toModel

theorem toEuclidean_child_normal (q : CollarSource) :
    toEuclidean (adjunctionCell trace trace q) 0 = (q.2:ℝ) := rfl

theorem toEuclidean_parent_normal (q : CollarSource) :
    toEuclidean (adjunctionLower (i := trace) trace q) 0 = -(q.2:ℝ) := rfl

theorem toEuclidean_child_tangent (q : CollarSource) (j : Fin 3) :
    toEuclidean (adjunctionCell trace trace q) j.succ = tangentCoordinates q.1 j := rfl

theorem toEuclidean_parent_tangent (q : CollarSource) (j : Fin 3) :
    toEuclidean (adjunctionLower (i := trace) trace q) j.succ = tangentCoordinates q.1 j := rfl

def actualNeighborhood (parentNegative childNegative : Bool) (c : ℝ) :=
  range (toActual parentNegative childNegative c)

def euclideanDomain := range toEuclidean

theorem isOpen_actualNeighborhood (parentNegative childNegative : Bool) (c : ℝ) :
    IsOpen (actualNeighborhood parentNegative childNegative c) :=
  (isOpenEmbedding_toActual parentNegative childNegative c).isOpen_range

theorem isOpen_euclideanDomain : IsOpen euclideanDomain := isOpenEmbedding_toEuclidean.isOpen_range

def actualRangeHomeomorph (parentNegative childNegative : Bool) (c : ℝ) :
    CartesianAdjunction ≃ₜ actualNeighborhood parentNegative childNegative c :=
  (isOpenEmbedding_toActual parentNegative childNegative c).isEmbedding.toHomeomorph

def euclideanRangeHomeomorph : CartesianAdjunction ≃ₜ euclideanDomain :=
  isOpenEmbedding_toEuclidean.isEmbedding.toHomeomorph

def interiorNeighborhoodHomeomorph (parentNegative childNegative : Bool) (c : ℝ) :
    euclideanDomain ≃ₜ actualNeighborhood parentNegative childNegative c :=
  euclideanRangeHomeomorph.symm.trans (actualRangeHomeomorph parentNegative childNegative c)

def interiorChart (parentNegative childNegative : Bool) (c : ℝ) :
    euclideanDomain → ActualPlumbingAttachment.Next parentNegative childNegative :=
  Subtype.val ∘ interiorNeighborhoodHomeomorph parentNegative childNegative c

theorem isOpenEmbedding_interiorChart (parentNegative childNegative : Bool) (c : ℝ) :
    IsOpenEmbedding (interiorChart parentNegative childNegative c) :=
  (isOpen_actualNeighborhood parentNegative childNegative c).isOpenEmbedding_subtypeVal.comp
    (interiorNeighborhoodHomeomorph parentNegative childNegative c).isOpenEmbedding

theorem interiorChart_model (parentNegative childNegative : Bool) (c : ℝ) (q : CartesianAdjunction) :
    interiorChart parentNegative childNegative c (euclideanRangeHomeomorph q) =
      toActual parentNegative childNegative c q := by
  change ((actualRangeHomeomorph parentNegative childNegative c)
    (euclideanRangeHomeomorph.symm (euclideanRangeHomeomorph q)) :
      ActualPlumbingAttachment.Next parentNegative childNegative) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem preimage_actual_image (parentNegative childNegative : Bool) (c : ℝ)
    (S : Set CartesianAdjunction) :
    adjunctionMk (outerMark childNegative) (ActualPlumbingAttachment.attachingMap parentNegative) ⁻¹'
      (toActual parentNegative childNegative c '' S) =
    Sum.map (childCoordinates childNegative c) (parentCoordinates parentNegative c) ''
      (adjunctionMk trace trace ⁻¹' S) :=
  RestrictedAdjunctionCoordinates.preimage_image (outerMark childNegative)
    (ActualPlumbingAttachment.attachingMap parentNegative) trace trace (mark c)
    (childCoordinates childNegative c) (parentCoordinates parentNegative c)
    (childCoordinates_trace childNegative c) (parentCoordinates_trace parentNegative c)
    (isClosedEmbedding_outerMark childNegative).injective
    (ActualPlumbingAttachment.isClosedEmbedding_attachingMap parentNegative).injective
    (lift_child_trace childNegative c) (lift_parent_trace parentNegative c) S

/-- Every interior point of the attaching solid torus has an actual open
Euclidean neighborhood. The normal disk coordinate can equal zero. -/
theorem exists_interiorChart_at_mark (parentNegative childNegative : Bool) (a : OuterTorus)
    (ha : ‖(a.2:Plane)‖<normalRadius) :
    ∃ c : ℝ, ∃ z : euclideanDomain,
      interiorChart parentNegative childNegative c z =
        ActualPlumbingAttachment.childInclusion parentNegative childNegative (outerMark childNegative a) := by
  obtain ⟨c,hc⟩ := exists_radiusWindow_center 3 (by norm_num) a.1
  let b : TangentialSource := (zeroAngle,⟨a.2,mem_ball_zero_iff.mpr ha⟩)
  have hb : mark c b = a := Prod.ext hc rfl
  let q : CartesianAdjunction := adjunctionCell trace trace (trace b)
  refine ⟨c,euclideanRangeHomeomorph q,?_⟩
  rw [interiorChart_model]
  change ActualPlumbingAttachment.childInclusion parentNegative childNegative
    (childCoordinates childNegative c (trace b)) = _
  rw [childCoordinates_trace,hb]

theorem exists_interiorChart_at_normal_zero (parentNegative childNegative : Bool)
    (z : sphere (0:Plane) 3) :
    ∃ c : ℝ, ∃ x : euclideanDomain,
      interiorChart parentNegative childNegative c x =
        ActualPlumbingAttachment.childInclusion parentNegative childNegative
          (outerMark childNegative (z,GlobalPlumbingCore.normalZero)) :=
  exists_interiorChart_at_mark parentNegative childNegative _ (by norm_num [GlobalPlumbingCore.normalZero,normalRadius])

end Poincare4D.ActualAttachmentInterior
