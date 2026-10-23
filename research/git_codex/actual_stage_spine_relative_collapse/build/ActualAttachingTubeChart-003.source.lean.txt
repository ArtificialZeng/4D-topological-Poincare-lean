import ActualAttachingTubeRadius

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageSpineRelativeCollapse
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteKinkGeneratorTubes ActualReembeddingContract ActualKinkyBlockCorner
variable {n : ℕ}

variable (sign : Fin n → Bool) (k : Fin n) (R : ℝ)
variable (hscope : univ ×ˢ closedBall (0 : Plane) R ⊆ originalOpenCoordinates sign k)

include hscope in
theorem wide_mem_open (p : TubeCoordinates R) :
    (p.1,(p.2 : Plane)) ∈ originalOpenCoordinates sign k :=
  hscope ⟨mem_univ _,ball_subset_closedBall p.2.2⟩

include hscope in
theorem wide_mem_protected (p : TubeCoordinates R) :
    (p.2 : Plane) ∈ ball (0 : Plane) (ExplicitProtectedTube.radius (sign k)) := by
  obtain ⟨q,_,hq⟩ := wide_mem_open sign k R hscope p
  have he := congrArg Prod.snd hq
  change (q.2 : Plane) = (p.2 : Plane) at he
  exact he ▸ q.2.2

def wideCoordinateInclusion (p : TubeCoordinates R) :
    TubeCoordinates (ExplicitProtectedTube.radius (sign k)) :=
  (p.1,⟨p.2,wide_mem_protected sign k R hscope p⟩)

theorem isOpenEmbedding_wideCoordinateInclusion :
    IsOpenEmbedding (wideCoordinateInclusion sign k R hscope) := by
  apply (isOpenEmbedding_coordinateInclusion (ExplicitProtectedTube.radius (sign k))).of_comp
    (wideCoordinateInclusion sign k R hscope)
  exact isOpenEmbedding_coordinateInclusion R

theorem wide_old_mem_range (p : TubeCoordinates R) :
    protectedOldInterior sign k (wideCoordinateInclusion sign k R hscope p) ∈
      range (boundaryOldMap sign) := by
  obtain ⟨q,hq,hqeq⟩ := wide_mem_open sign k R hscope p
  have he : q = wideCoordinateInclusion sign k R hscope p := by
    apply (isOpenEmbedding_coordinateInclusion _).injective
    exact hqeq
  exact he ▸ hq

def boundaryOldRangeHomeomorph : CommonBoundary sign ≃ₜ range (boundaryOldMap sign) :=
  (isOpenEmbedding_boundaryOldMap sign).isEmbedding.toHomeomorph

def wideBoundaryLift (p : TubeCoordinates R) : CommonBoundary sign :=
  (boundaryOldRangeHomeomorph sign).symm
    ⟨protectedOldInterior sign k (wideCoordinateInclusion sign k R hscope p),
      wide_old_mem_range sign k R hscope p⟩

theorem wideBoundaryLift_spec (p : TubeCoordinates R) :
    boundaryOldMap sign (wideBoundaryLift sign k R hscope p) =
      protectedOldInterior sign k (wideCoordinateInclusion sign k R hscope p) :=
  congrArg Subtype.val ((boundaryOldRangeHomeomorph sign).apply_symm_apply _)

theorem isOpenEmbedding_wideBoundaryLift :
    IsOpenEmbedding (wideBoundaryLift sign k R hscope) := by
  apply (isOpenEmbedding_boundaryOldMap sign).of_comp (wideBoundaryLift sign k R hscope)
  have he : boundaryOldMap sign ∘ wideBoundaryLift sign k R hscope =
      protectedOldInterior sign k ∘ wideCoordinateInclusion sign k R hscope :=
    funext (wideBoundaryLift_spec sign k R hscope)
  rw [he]
  exact (isOpenEmbedding_protectedOldInterior sign k).comp
    (isOpenEmbedding_wideCoordinateInclusion sign k R hscope)

def wideBoundaryChart (p : TubeCoordinates R) : FiniteKinkBoundary.BoundarySpace sign :=
  boundaryActualMap sign (wideBoundaryLift sign k R hscope p)

theorem isOpenEmbedding_wideBoundaryChart :
    IsOpenEmbedding (wideBoundaryChart sign k R hscope) :=
  (isOpenEmbedding_boundaryActualMap sign).comp
    (isOpenEmbedding_wideBoundaryLift sign k R hscope)

theorem wideBoundaryChart_avoids_collar (p : TubeCoordinates R) :
    (wideBoundaryChart sign k R hscope p).val ∉ range (FiniteChildOuterCollar.collar sign) := by
  rintro ⟨q,hq⟩
  exact ExplicitFiniteGeneratorTubes.actualMap_ne_outerCollar sign
    (wideBoundaryLift sign k R hscope p).val q hq.symm

theorem wideBoundaryChart_positive (p : TubeCoordinates R) :
    (wideBoundaryChart sign k R hscope p).val ∈ positiveBoundary sign := by
  apply subset_closure
  refine ⟨(wideBoundaryChart sign k R hscope p).2, ?_⟩
  intro h
  rw [negativeFace_eq_raw] at h
  obtain ⟨a,ha⟩ := h
  apply wideBoundaryChart_avoids_collar sign k R hscope p
  exact ⟨(a,0),(FiniteChildOuterCollar.collar_zero sign a).trans ha⟩

def widePositiveChart : C(TubeCoordinates R, PositiveBoundary sign) where
  toFun p := ⟨(wideBoundaryChart sign k R hscope p).val,
    wideBoundaryChart_positive sign k R hscope p⟩
  continuous_toFun := (continuous_subtype_val.comp
    (isOpenEmbedding_wideBoundaryChart sign k R hscope).continuous).subtype_mk _

def positiveToBoundary (sign : Fin n → Bool) :
    PositiveBoundary sign → FiniteKinkBoundary.BoundarySpace sign :=
  fun p => ⟨p.val, closure_minimal sdiff_subset (FiniteKinkBoundary.isClosed_boundarySet sign) p.2⟩

theorem continuous_positiveToBoundary (sign : Fin n → Bool) :
    Continuous (positiveToBoundary sign) := continuous_subtype_val.subtype_mk _

theorem isOpenEmbedding_widePositiveChart :
    IsOpenEmbedding (widePositiveChart sign k R hscope) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    (widePositiveChart sign k R hscope).continuous
  · intro p q hpq
    apply (isOpenEmbedding_wideBoundaryChart sign k R hscope).injective
    exact Subtype.ext (congrArg (fun x : PositiveBoundary sign => x.val) hpq)
  · intro S hS
    have he : (widePositiveChart sign k R hscope) '' S =
        (positiveToBoundary sign) ⁻¹' ((wideBoundaryChart sign k R hscope) '' S) := by
      ext p
      constructor
      · rintro ⟨q,hq,rfl⟩
        exact ⟨q,hq,rfl⟩
      · rintro ⟨q,hq,hqp⟩
        exact ⟨q,hq,Subtype.ext (congrArg (fun x : FiniteKinkBoundary.BoundarySpace sign => x.val) hqp)⟩
    rw [he]
    exact ((isOpenEmbedding_wideBoundaryChart sign k R hscope).isOpenMap S hS).preimage
      (continuous_positiveToBoundary sign)

theorem widePositiveChart_restrict
    (hR : ExplicitFiniteGeneratorTubes.radius sign k < R)
    (z : loopCircle) (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)) :
    (widePositiveChart sign k R hscope
      (z,⟨w.val,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp w.2).trans_lt hR)⟩)).val =
      ExplicitFiniteGeneratorTubes.tube sign k (z,w) := by
  apply congrArg (actualMap sign)
  apply (isOpenEmbedding_oldMap sign).injective
  have he := congrArg Subtype.val (wideBoundaryLift_spec sign k R hscope
    (z,⟨w.val,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp w.2).trans_lt hR)⟩))
  exact he.trans (ExplicitFiniteGeneratorTubes.coordinateLift_spec sign k (z,w)).symm

end Poincare4D.ActualStageSpineRelativeCollapse
