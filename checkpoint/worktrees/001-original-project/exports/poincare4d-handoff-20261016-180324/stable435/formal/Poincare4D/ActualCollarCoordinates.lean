import Poincare4D.ActualPlumbingAttachment
import Poincare4D.AttachingTubeInwardCollar
import Poincare4D.PlumbingOuterCornerCharts

/-! Actual open collar coordinates on both pieces of the ordinary plumbing
attachment. The parent coordinates use the larger original tube, so they
extend beyond the edge of the protected attaching solid torus. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualAttachmentEdge

open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open LocalPlumbingInwardCollar (Time timeToInterval zeroTime)

abbrev ChildSource := OuterTorus × Time

def childCoordinates (negative : Bool) (p : ChildSource) : Space negative :=
  GlobalPlumbingCollar.collar negative (p.1,timeToInterval p.2)

theorem continuous_childCoordinates (negative : Bool) : Continuous (childCoordinates negative) :=
  (GlobalPlumbingCollar.isClosedEmbedding_collar negative).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.subtype_mk _ |>.comp continuous_snd))

theorem range_childCoordinates (negative : Bool) :
    range (childCoordinates negative) = GlobalPlumbingCollar.outerNeighborhood negative := by
  ext q
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨GlobalPlumbingCollar.collarOutside (p.1,timeToInterval p.2),?_,rfl⟩
    change 2 < ‖GlobalPlumbingCollar.collarBase p.1.1 (timeToInterval p.2)‖
    rw [GlobalPlumbingCollar.norm_collarBase]
    have := p.2.2.2
    change (p.2:ℝ) < 1 at this
    change 2 < 3-(p.2:ℝ)
    linarith
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨⟨a,t⟩,he⟩ := GlobalPlumbingCollar.outerOpen_subset_range_collarOutside hx
    have ht : (t:ℝ) < 1 := by
      have hn := congrArg (fun q : Outside => ‖(q.1:Plane)‖) he
      change ‖GlobalPlumbingCollar.collarBase a.1 t‖ = _ at hn
      rw [GlobalPlumbingCollar.norm_collarBase] at hn
      change 2 < ‖(x.1:Plane)‖ at hx
      linarith
    refine ⟨(a,⟨t,t.2.1,ht⟩),?_⟩
    exact congrArg (outsideInclusion negative) he

theorem isOpenEmbedding_childCoordinates (negative : Bool) :
    IsOpenEmbedding (childCoordinates negative) := by
  refine ⟨(GlobalPlumbingCollar.isClosedEmbedding_collar negative).isEmbedding.comp ?_,?_⟩
  · have ht : IsEmbedding timeToInterval :=
      IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
        IsEmbedding.subtypeVal
    exact IsEmbedding.id.prodMap ht
  · rw [range_childCoordinates]
    exact GlobalPlumbingCollar.isOpen_outerNeighborhood negative

def childMark (a : OuterTorus) : ChildSource := (a,zeroTime)

theorem childCoordinates_mark (negative : Bool) (a : OuterTorus) :
    childCoordinates negative (childMark a) = outerMark negative a :=
  GlobalPlumbingCollar.collar_zero negative a

def sideToBoundary (negative : Bool) : GlobalPlumbingInwardCollar.Side negative → BoundarySpace negative :=
  fun p => ⟨p.1,p.2.1⟩

theorem isOpenEmbedding_sideToBoundary (negative : Bool) :
    IsOpenEmbedding (sideToBoundary negative) := by
  refine ⟨IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
    IsEmbedding.subtypeVal,?_⟩
  have he : range (sideToBoundary negative) =
      {p : BoundarySpace negative | (p:Space negative) ∉ range (GlobalPlumbingCollar.collar negative)} := by
    ext p
    constructor
    · rintro ⟨q,rfl⟩
      exact q.2.2
    · intro hp
      exact ⟨⟨p,⟨p.2,hp⟩⟩,rfl⟩
  rw [he]
  exact (GlobalPlumbingCollar.isClosedEmbedding_collar negative).isClosed_range.isOpen_compl.preimage
    continuous_subtype_val

abbrev RawTubeSource (negative : Bool) :=
  loopCircle × ball (0:Plane) (BoundaryPeriodicTube.radius negative)

def tubeSideSet (negative : Bool) : Set (RawTubeSource negative) :=
  {p | (BoundaryPeriodicTube.interiorTube negative p : Space negative) ∉
    range (GlobalPlumbingCollar.collar negative)}

theorem isOpen_tubeSideSet (negative : Bool) : IsOpen (tubeSideSet negative) :=
  (GlobalPlumbingCollar.isClosedEmbedding_collar negative).isClosed_range.isOpen_compl.preimage
    (continuous_subtype_val.comp (BoundaryPeriodicTube.isOpenEmbedding_interiorTube negative).continuous)

abbrev TubeSource (negative : Bool) := tubeSideSet negative

def boundaryCoordinates (negative : Bool) (p : TubeSource negative) :
    GlobalPlumbingInwardCollar.Side negative :=
  ⟨BoundaryPeriodicTube.interiorTube negative p.1,
    (BoundaryPeriodicTube.interiorTube negative p.1).2,p.2⟩

theorem isOpenEmbedding_boundaryCoordinates (negative : Bool) :
    IsOpenEmbedding (boundaryCoordinates negative) :=
  IsOpenEmbedding.of_comp _ (isOpenEmbedding_sideToBoundary negative)
    ((BoundaryPeriodicTube.isOpenEmbedding_interiorTube negative).comp
      (isOpen_tubeSideSet negative).isOpenEmbedding_subtypeVal)

abbrev ParentSource (negative : Bool) := TubeSource negative × Time

def parentCoordinates (negative : Bool) : ParentSource negative → Space negative :=
  GlobalPlumbingInwardCollar.collarToSpace negative ∘ Prod.map (boundaryCoordinates negative) id

theorem isOpenEmbedding_parentCoordinates (negative : Bool) :
    IsOpenEmbedding (parentCoordinates negative) :=
  (GlobalPlumbingInwardCollar.isOpenEmbedding_collarToSpace negative).comp
    ((isOpenEmbedding_boundaryCoordinates negative).prodMap IsOpenEmbedding.id)

def scaledNormal (negative : Bool) (a : OuterTorus) :
    ball (0:Plane) (BoundaryPeriodicTube.radius negative) :=
  ⟨BoundaryTubeMarking.diskScale normalRadius (BoundaryProtectedTube.radius negative)
    (by norm_num) (BoundaryProtectedTube.radius_pos negative) a.2,
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp
      (BoundaryTubeMarking.diskScale normalRadius (BoundaryProtectedTube.radius negative)
        (by norm_num) (BoundaryProtectedTube.radius_pos negative) a.2).2).trans_lt
          (BoundaryProtectedTube.radius_lt negative))⟩

def tubeMark (negative : Bool) (a : OuterTorus) : TubeSource negative :=
  ⟨(BoundaryTubeMarking.circleCoordinate a.1,scaledNormal negative a),
    BoundaryTubeMarking.attachMap_avoids_collar negative a⟩

def parentMark (negative : Bool) (a : OuterTorus) : ParentSource negative :=
  (tubeMark negative a,zeroTime)

theorem parentCoordinates_mark (negative : Bool) (a : OuterTorus) :
    parentCoordinates negative (parentMark negative a) = BoundaryTubeMarking.attachMap negative a :=
  GlobalPlumbingInwardCollar.collarToSpace_zero negative (boundaryCoordinates negative (tubeMark negative a))

theorem coordinate_seam (parentNegative childNegative : Bool) (a : OuterTorus) :
    ActualPlumbingAttachment.childInclusion parentNegative childNegative
      (childCoordinates childNegative (childMark a)) =
    ActualPlumbingAttachment.parentInclusion parentNegative childNegative
      (parentCoordinates parentNegative (parentMark parentNegative a)) := by
  rw [childCoordinates_mark,parentCoordinates_mark]
  exact ActualPlumbingAttachment.attaching_coherence parentNegative childNegative a

theorem protected_mark_mem_range_parentCoordinates (negative : Bool) (a : OuterTorus) :
    BoundaryTubeMarking.attachMap negative a ∈ range (parentCoordinates negative) :=
  ⟨parentMark negative a,parentCoordinates_mark negative a⟩

theorem outer_mark_mem_range_childCoordinates (negative : Bool) (a : OuterTorus) :
    outerMark negative a ∈ range (childCoordinates negative) :=
  ⟨childMark a,childCoordinates_mark negative a⟩

end Poincare4D.ActualAttachmentEdge
