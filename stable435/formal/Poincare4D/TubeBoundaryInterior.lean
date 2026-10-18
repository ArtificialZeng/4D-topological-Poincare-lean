import Poincare4D.TubeBoundary
import Mathlib.Topology.LocalAtTarget

/-! Entire transverse disk interiors are actual open product neighborhoods
in the literal physical boundary, by full-source boundary compatibility. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkGeneratorTubes
open Set Metric Topology GlobalSelfPlumbing

abbrev CommonBoundary (sign : Bool→Bool) := actualMap sign ⁻¹' TwoKinkBoundary.boundarySet sign

def boundaryActualMap (sign : Bool→Bool) : CommonBoundary sign→TwoKinkBoundary.BoundarySpace sign :=
  (TwoKinkBoundary.boundarySet sign).restrictPreimage (actualMap sign)

theorem isOpenEmbedding_boundaryActualMap (sign : Bool→Bool) :
    IsOpenEmbedding (boundaryActualMap sign) :=
  (isOpenEmbedding_actualMap sign).restrictPreimage _

def boundaryOldMap (sign : Bool→Bool) : CommonBoundary sign→modelBoundary sign :=
  fun p=>⟨oldMap sign p,(actualMap_mem_boundary_iff sign p).mp p.2⟩

theorem isOpenEmbedding_boundaryOldMap (sign : Bool→Bool) : IsOpenEmbedding (boundaryOldMap sign) := by
  let e : CommonBoundary sign≃ₜ(oldMap sign ⁻¹' modelBoundary sign) :=
    Homeomorph.setCongr (Set.ext (actualMap_mem_boundary_iff sign))
  exact ((isOpenEmbedding_oldMap sign).restrictPreimage (modelBoundary sign)).comp e.isOpenEmbedding

def oldBoundaryInclusion (sign : Bool→Bool) (k : Bool) :
    GlobalPlumbingBoundaryDefs.BoundarySpace (sign k)→modelBoundary sign :=
  fun p=>⟨⟨k,(p:Space (sign k))⟩,p.2⟩

theorem isOpenEmbedding_oldBoundaryInclusion (sign : Bool→Bool) (k : Bool) :
    IsOpenEmbedding (oldBoundaryInclusion sign k) :=
  IsOpenEmbedding.sigmaMk.restrictPreimage (modelBoundary sign)

def interiorDiskInclusion (sign : Bool→Bool) (k : Bool) : ball (0:Plane) (radius sign k)→
    ball (0:Plane) (BoundaryProtectedTube.radius (sign k)) :=
  Set.inclusion (ball_subset_ball (radius_lt sign k).le)

theorem isOpenEmbedding_interiorDiskInclusion (sign : Bool→Bool) (k : Bool) :
    IsOpenEmbedding (interiorDiskInclusion sign k) :=
  .of_comp _ isOpen_ball.isOpenEmbedding_subtypeVal isOpen_ball.isOpenEmbedding_subtypeVal

def boundaryInteriorLift (sign : Bool→Bool) (k : Bool)
    (p : DifferentialGeometry.Topology.loopCircle×ball (0:Plane) (radius sign k)) : CommonBoundary sign :=
  ⟨coordinateLift sign k (p.1,⟨p.2,ball_subset_closedBall p.2.2⟩),tube_mem_boundary sign k _⟩

theorem boundaryOldMap_interior (sign : Bool→Bool) (k : Bool)
    (p : DifferentialGeometry.Topology.loopCircle×ball (0:Plane) (radius sign k)) :
    boundaryOldMap sign (boundaryInteriorLift sign k p)=
      oldBoundaryInclusion sign k (BoundaryProtectedTube.interiorTube (sign k)
        (p.1,interiorDiskInclusion sign k p.2)) := by
  apply Subtype.ext
  exact coordinateLift_spec sign k _

theorem isOpenEmbedding_boundaryInteriorLift (sign : Bool→Bool) (k : Bool) :
    IsOpenEmbedding (boundaryInteriorLift sign k) := by
  apply (isOpenEmbedding_boundaryOldMap sign).of_comp (boundaryInteriorLift sign k)
  have he : boundaryOldMap sign∘boundaryInteriorLift sign k=
      oldBoundaryInclusion sign k∘BoundaryProtectedTube.interiorTube (sign k)∘
        Prod.map id (interiorDiskInclusion sign k) := funext (boundaryOldMap_interior sign k)
  rw [he]
  exact (isOpenEmbedding_oldBoundaryInclusion sign k).comp
    ((BoundaryProtectedTube.isOpenEmbedding_interiorTube (sign k)).comp
      (IsOpenEmbedding.id.prodMap (isOpenEmbedding_interiorDiskInclusion sign k)))

def interiorBoundaryTube (sign : Bool→Bool) (k : Bool)
    (p : DifferentialGeometry.Topology.loopCircle×ball (0:Plane) (radius sign k)) : TwoKinkBoundary.BoundarySpace sign :=
  boundaryTube sign k (p.1,⟨p.2,ball_subset_closedBall p.2.2⟩)

theorem isOpenEmbedding_interiorBoundaryTube (sign : Bool→Bool) (k : Bool) :
    IsOpenEmbedding (interiorBoundaryTube sign k) :=
  (isOpenEmbedding_boundaryActualMap sign).comp (isOpenEmbedding_boundaryInteriorLift sign k)

end Poincare4D.TwoKinkGeneratorTubes
