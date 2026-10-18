import Poincare4D.PolarModelCoordinates

/-! Cartesian normal-disk coordinates on both actual collar pieces at an
interior point of the attaching solid torus. The normal disk includes zero. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualAttachmentInterior

open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing BoundaryPhaseCoordinates
open LocalPlumbingInwardCollar (Time zeroTime)

abbrev TangentialSource := AngleWindow × ball (0:Plane) normalRadius
abbrev CollarSource := TangentialSource × Time

def diskInterior (z : ball (0:Plane) normalRadius) : closedBall (0:Plane) normalRadius :=
  ⟨z,ball_subset_closedBall z.2⟩

theorem isOpenEmbedding_diskInterior : IsOpenEmbedding diskInterior := by
  refine ⟨IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
    IsEmbedding.subtypeVal,?_⟩
  have he : range diskInterior = {z : closedBall (0:Plane) normalRadius | ‖(z:Plane)‖<normalRadius} := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact mem_ball_zero_iff.mp w.2
    · intro hz
      exact ⟨⟨z,mem_ball_zero_iff.mpr hz⟩,rfl⟩
  rw [he]
  exact isOpen_lt continuous_subtype_val.norm continuous_const

def mark (c : ℝ) (a : TangentialSource) : OuterTorus :=
  (radiusWindow 3 (by norm_num) c a.1,diskInterior a.2)

theorem isOpenEmbedding_mark (c : ℝ) : IsOpenEmbedding (mark c) :=
  (isOpenEmbedding_radiusWindow 3 (by norm_num) c).prodMap isOpenEmbedding_diskInterior

def childCoordinates (negative : Bool) (c : ℝ) : CollarSource → Space negative :=
  ActualAttachmentEdge.childCoordinates negative ∘ Prod.map (mark c) id

theorem isOpenEmbedding_childCoordinates (negative : Bool) (c : ℝ) :
    IsOpenEmbedding (childCoordinates negative c) :=
  (ActualAttachmentEdge.isOpenEmbedding_childCoordinates negative).comp
    ((isOpenEmbedding_mark c).prodMap IsOpenEmbedding.id)

def boundaryParameter (negative : Bool) (c : ℝ) (a : TangentialSource) :
    ActualAttachmentEdge.TubeSource negative := ActualAttachmentEdge.tubeMark negative (mark c a)

def normalParameter (negative : Bool) (z : ball (0:Plane) normalRadius) :
    ball (0:Plane) (BoundaryPeriodicTube.radius negative) :=
  ActualAttachmentEdge.scaledNormal negative (radiusWindow 3 (by norm_num) 0 zeroAngle,diskInterior z)

theorem isOpenEmbedding_normalParameter (negative : Bool) :
    IsOpenEmbedding (normalParameter negative) := by
  apply IsOpenEmbedding.of_comp _ isOpen_ball.isOpenEmbedding_subtypeVal
  exact (ActualAttachmentEdge.planeScale (BoundaryProtectedTube.radius negative/normalRadius)
    (div_ne_zero (BoundaryProtectedTube.radius_pos negative).ne' (by norm_num))).isOpenEmbedding.comp
      isOpen_ball.isOpenEmbedding_subtypeVal

theorem isOpenEmbedding_boundaryParameter (negative : Bool) (c : ℝ) :
    IsOpenEmbedding (boundaryParameter negative c) := by
  apply IsOpenEmbedding.of_comp _
    (ActualAttachmentEdge.isOpen_tubeSideSet negative).isOpenEmbedding_subtypeVal
  exact (ActualAttachmentEdge.isOpenEmbedding_baseCircleWindow c).prodMap
    (isOpenEmbedding_normalParameter negative)

def parentCoordinates (negative : Bool) (c : ℝ) : CollarSource → Space negative :=
  ActualAttachmentEdge.parentCoordinates negative ∘ Prod.map (boundaryParameter negative c) id

theorem isOpenEmbedding_parentCoordinates (negative : Bool) (c : ℝ) :
    IsOpenEmbedding (parentCoordinates negative c) :=
  (ActualAttachmentEdge.isOpenEmbedding_parentCoordinates negative).comp
    ((isOpenEmbedding_boundaryParameter negative c).prodMap IsOpenEmbedding.id)

def trace (a : TangentialSource) : CollarSource := (a,zeroTime)

theorem childCoordinates_trace (negative : Bool) (c : ℝ) (a : TangentialSource) :
    childCoordinates negative c (trace a) = outerMark negative (mark c a) :=
  ActualAttachmentEdge.childCoordinates_mark negative (mark c a)

theorem parentCoordinates_trace (negative : Bool) (c : ℝ) (a : TangentialSource) :
    parentCoordinates negative c (trace a) = BoundaryTubeMarking.attachMap negative (mark c a) :=
  ActualAttachmentEdge.parentCoordinates_mark negative (mark c a)

theorem lift_child_trace (negative : Bool) (c : ℝ) (a : OuterTorus) (q : CollarSource)
    (h : outerMark negative a = childCoordinates negative c q) :
    ∃ a₀ : TangentialSource, trace a₀ = q ∧ mark c a₀ = a := by
  have he : ActualAttachmentEdge.childMark a = (mark c q.1,q.2) :=
    (ActualAttachmentEdge.isOpenEmbedding_childCoordinates negative).injective
      ((ActualAttachmentEdge.childCoordinates_mark negative a).trans h)
  have ht : zeroTime = q.2 := congrArg (fun p : ActualAttachmentEdge.ChildSource => p.2) he
  refine ⟨q.1,Prod.ext rfl ht,?_⟩
  exact (congrArg (fun p : ActualAttachmentEdge.ChildSource => p.1) he).symm

theorem lift_parent_trace (negative : Bool) (c : ℝ) (a : OuterTorus) (q : CollarSource)
    (h : BoundaryTubeMarking.attachMap negative a = parentCoordinates negative c q) :
    ∃ a₀ : TangentialSource, trace a₀ = q ∧ mark c a₀ = a := by
  have he : ActualAttachmentEdge.parentMark negative a = (boundaryParameter negative c q.1,q.2) :=
    (ActualAttachmentEdge.isOpenEmbedding_parentCoordinates negative).injective
      ((ActualAttachmentEdge.parentCoordinates_mark negative a).trans h)
  have ht : zeroTime = q.2 := congrArg (fun p : ActualAttachmentEdge.ParentSource negative => p.2) he
  have hq : trace q.1 = q := Prod.ext rfl ht
  refine ⟨q.1,hq,(BoundaryTubeMarking.isClosedEmbedding_attachMap negative).injective ?_⟩
  exact (parentCoordinates_trace negative c q.1).symm.trans
    ((congrArg (parentCoordinates negative c) hq).trans h.symm)

end Poincare4D.ActualAttachmentInterior
