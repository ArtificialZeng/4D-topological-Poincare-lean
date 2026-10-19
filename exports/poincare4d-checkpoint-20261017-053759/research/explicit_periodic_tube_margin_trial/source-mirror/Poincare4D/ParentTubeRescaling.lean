import Poincare4D.CollarBoundaryCoordinates
import Poincare4D.FiniteChildOuterModel

/-! Actual common four-dimensional collar coordinates for a protected tube
and any smaller positive tube. The ambient transverse disk is open and
extends beyond the complete closed attaching disk, including its edge. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkAttachmentAtlas
open Set Metric Topology ContinuousMap Function
open DifferentialGeometry.Topology GlobalSelfPlumbing
open LocalPlumbingInwardCollar (Time zeroTime)
open ActualAttachmentEdge (RawTubeSource TubeSource ParentSource tubeSideSet tubeMark)
variable (negative:Bool) (δ:ℝ) (hδ:0<δ) (hsmall:δ≤BoundaryProtectedTube.radius negative)

def tubeRatio : ℝ := δ/BoundaryProtectedTube.radius negative

include hδ in
 theorem tubeRatio_pos : 0<tubeRatio negative δ := div_pos hδ (BoundaryProtectedTube.radius_pos negative)
include hsmall in
 theorem tubeRatio_le_one : tubeRatio negative δ≤1 :=
  (div_le_one (BoundaryProtectedTube.radius_pos negative)).mpr hsmall

def tubeDiskScale : ball (0:Plane) (BoundaryPeriodicTube.radius negative)→
    ball (0:Plane) (BoundaryPeriodicTube.radius negative) :=
  fun z=>⟨tubeRatio negative δ • (z:Plane),mem_ball_zero_iff.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (tubeRatio_pos negative δ hδ)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (tubeRatio_le_one negative δ hsmall)).trans_lt
      (mem_ball_zero_iff.mp z.2))⟩

theorem isOpenEmbedding_tubeDiskScale : IsOpenEmbedding (tubeDiskScale negative δ hδ hsmall) := by
  have hs:IsOpenEmbedding (fun z:ball (0:Plane) (BoundaryPeriodicTube.radius negative)=>tubeRatio negative δ • (z:Plane)) :=
    (Homeomorph.smulOfNeZero (tubeRatio negative δ) (tubeRatio_pos negative δ hδ).ne').isOpenEmbedding.comp
      isOpen_ball.isOpenEmbedding_subtypeVal
  exact TwoKinkAtlas.isOpenEmbedding_intoSubset _ hs _ _

def rawTubeScale : RawTubeSource negative→RawTubeSource negative :=
  Prod.map id (tubeDiskScale negative δ hδ hsmall)

theorem isOpenEmbedding_rawTubeScale : IsOpenEmbedding (rawTubeScale negative δ hδ hsmall) :=
  IsOpenEmbedding.id.prodMap (isOpenEmbedding_tubeDiskScale negative δ hδ hsmall)

def sideScaleSet : Set (TubeSource negative) :=
  {p | rawTubeScale negative δ hδ hsmall p.val∈tubeSideSet negative}

theorem isOpen_sideScaleSet : IsOpen (sideScaleSet negative δ hδ hsmall) :=
  (ActualAttachmentEdge.isOpen_tubeSideSet negative).preimage
    ((isOpenEmbedding_rawTubeScale negative δ hδ hsmall).continuous.comp continuous_subtype_val)

abbrev SideScaleSource := sideScaleSet negative δ hδ hsmall

def sideScale : SideScaleSource negative δ hδ hsmall→TubeSource negative :=
  fun p=>⟨rawTubeScale negative δ hδ hsmall p.val.val,p.2⟩

theorem isOpenEmbedding_sideScale : IsOpenEmbedding (sideScale negative δ hδ hsmall) := by
  apply IsOpenEmbedding.of_comp _
    (ActualAttachmentEdge.isOpen_tubeSideSet negative).isOpenEmbedding_subtypeVal
  exact (isOpenEmbedding_rawTubeScale negative δ hδ hsmall).comp
    ((ActualAttachmentEdge.isOpen_tubeSideSet negative).isOpenEmbedding_subtypeVal.comp
      (isOpen_sideScaleSet negative δ hδ hsmall).isOpenEmbedding_subtypeVal)

abbrev RescalingSource := SideScaleSource negative δ hδ hsmall×Time

def parentOldMap : RescalingSource negative δ hδ hsmall→Space negative :=
  ActualAttachmentEdge.parentCoordinates negative ∘ Prod.map Subtype.val id

def parentRescaledMap : RescalingSource negative δ hδ hsmall→Space negative :=
  ActualAttachmentEdge.parentCoordinates negative ∘ Prod.map (sideScale negative δ hδ hsmall) id

theorem isOpenEmbedding_parentOldMap : IsOpenEmbedding (parentOldMap negative δ hδ hsmall) :=
  (ActualAttachmentEdge.isOpenEmbedding_parentCoordinates negative).comp
    ((isOpen_sideScaleSet negative δ hδ hsmall).isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)

theorem isOpenEmbedding_parentRescaledMap : IsOpenEmbedding (parentRescaledMap negative δ hδ hsmall) :=
  (ActualAttachmentEdge.isOpenEmbedding_parentCoordinates negative).comp
    ((isOpenEmbedding_sideScale negative δ hδ hsmall).prodMap IsOpenEmbedding.id)

def rescaledMark (a:OuterTorus) : OuterTorus :=
  (a.1,⟨tubeRatio negative δ • (a.2:Plane),mem_closedBall_zero_iff.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (tubeRatio_pos negative δ hδ)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (tubeRatio_le_one negative δ hsmall)).trans
      (mem_closedBall_zero_iff.mp a.2.2))⟩)

theorem rescaledMark_normal (a:OuterTorus) :
    ((rescaledMark negative δ hδ hsmall a).2:Plane)=tubeRatio negative δ • (a.2:Plane) := rfl

theorem rawTubeScale_mark (a:OuterTorus) :
    rawTubeScale negative δ hδ hsmall (tubeMark negative a).val=
      (tubeMark negative (rescaledMark negative δ hδ hsmall a)).val := by
  apply Prod.ext
  · rfl
  apply Subtype.ext
  change tubeRatio negative δ • ((BoundaryProtectedTube.radius negative/normalRadius) • (a.2:Plane))=
    (BoundaryProtectedTube.radius negative/normalRadius) • (tubeRatio negative δ • (a.2:Plane))
  rw [smul_smul,smul_smul,mul_comm]

def rescalingMark (a:OuterTorus) : RescalingSource negative δ hδ hsmall :=
  (⟨tubeMark negative a,by
    change rawTubeScale negative δ hδ hsmall (tubeMark negative a).val∈tubeSideSet negative
    rw [rawTubeScale_mark]
    exact (tubeMark negative (rescaledMark negative δ hδ hsmall a)).2⟩,zeroTime)

theorem parentOldMap_mark (a:OuterTorus) :
    parentOldMap negative δ hδ hsmall (rescalingMark negative δ hδ hsmall a)=
      BoundaryTubeMarking.attachMap negative a :=
  ActualAttachmentEdge.parentCoordinates_mark negative a

theorem parentRescaledMap_mark (a:OuterTorus) :
    parentRescaledMap negative δ hδ hsmall (rescalingMark negative δ hδ hsmall a)=
      BoundaryTubeMarking.attachMap negative (rescaledMark negative δ hδ hsmall a) := by
  have he:sideScale negative δ hδ hsmall (rescalingMark negative δ hδ hsmall a).1=
      tubeMark negative (rescaledMark negative δ hδ hsmall a) := by
    apply Subtype.ext
    exact rawTubeScale_mark negative δ hδ hsmall a
  change ActualAttachmentEdge.parentCoordinates negative
    (sideScale negative δ hδ hsmall (rescalingMark negative δ hδ hsmall a).1,zeroTime)=_
  rw [he]
  exact ActualAttachmentEdge.parentCoordinates_mark negative _

theorem parentOldMap_boundary_iff (p:RescalingSource negative δ hδ hsmall) :
    parentOldMap negative δ hδ hsmall p∈GlobalPlumbingBoundaryDefs.boundarySet negative ↔ (p.2:ℝ)=0 :=
  ActualAttachmentBoundary.parentCoordinates_mem_boundary_iff negative _

theorem parentRescaledMap_boundary_iff (p:RescalingSource negative δ hδ hsmall) :
    parentRescaledMap negative δ hδ hsmall p∈GlobalPlumbingBoundaryDefs.boundarySet negative ↔ (p.2:ℝ)=0 :=
  ActualAttachmentBoundary.parentCoordinates_mem_boundary_iff negative _

theorem rescaling_boundary_iff (p:RescalingSource negative δ hδ hsmall) :
    parentOldMap negative δ hδ hsmall p∈GlobalPlumbingBoundaryDefs.boundarySet negative ↔
      parentRescaledMap negative δ hδ hsmall p∈GlobalPlumbingBoundaryDefs.boundarySet negative :=
  (parentOldMap_boundary_iff negative δ hδ hsmall p).trans
    (parentRescaledMap_boundary_iff negative δ hδ hsmall p).symm
end Poincare4D.FiniteKinkAttachmentAtlas
