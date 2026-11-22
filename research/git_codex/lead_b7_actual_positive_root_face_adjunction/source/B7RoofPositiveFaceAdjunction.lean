import B7PositiveBoundaryAdjunction
import B7ActualSingleLongitudeQuotient

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

open Set Metric Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace Poincare4D.B7PositiveRoot

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContract (PositiveBoundary)
open GlobalSelfPlumbing (Plane normalRadius)
open B7Roof (sign rootBlock positiveFace)
open B7RoofCover (Input Radii rootMarkedLongitude parentLongitudeParameter seam)
open B7Parent (parentIn attach)

def positiveBoundaryIntoRoof (Q : LevelTree) : PositiveBoundary (sign Q) → ↥(positiveFace Q) :=
  fun x => ⟨rootBlock Q x.val, ⟨x.val,x.2,rfl⟩⟩

private theorem continuous_positiveBoundaryIntoRoof (Q : LevelTree) :
    Continuous (positiveBoundaryIntoRoof Q) :=
  ((rootBlock Q).continuous.comp continuous_subtype_val).subtype_mk _

def positiveBoundaryRoofHomeo (Q : LevelTree) :
    PositiveBoundary (sign Q) ≃ₜ ↥(positiveFace Q) := by
  letI : CompactSpace (PositiveBoundary (sign Q)) :=
    (positiveBoundaryAdjunction (sign Q)).compactSpace
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (positiveBoundaryIntoRoof Q) ⟨by
      intro x y h
      exact Subtype.ext ((B7Roof.rootBlock_embedding Q).injective (congrArg Subtype.val h)), by
      rintro ⟨_,⟨x,hx,rfl⟩⟩
      exact ⟨⟨x,hx⟩,rfl⟩⟩)
    (continuous_positiveBoundaryIntoRoof Q)

def roofPositiveFaceAdjunction (Q : LevelTree) :
    PositiveAdjunction (sign Q) ≃ₜ ↥(positiveFace Q) :=
  (positiveBoundaryAdjunction (sign Q)).trans (positiveBoundaryRoofHomeo Q)

theorem roofPositiveFaceAdjunction_apply (Q : LevelTree) (x : PositiveAdjunction (sign Q)) :
    (roofPositiveFaceAdjunction Q x).val = rootBlock Q (positiveBoundaryAdjunction (sign Q) x).val := rfl

theorem roofPositiveFaceAdjunction_outside (Q : LevelTree) (p : OutsideRim _) :
    (roofPositiveFaceAdjunction Q (adjunctionLower (i := attachCell (sign Q)) attachOutside p)).val =
      rootBlock Q (FiniteKinkPlumbing.outsideInclusion (sign Q) (outsideRimIn p)) := rfl

theorem roofPositiveFaceAdjunction_end (Q : LevelTree) (k : Fin _) (e : Bool) (p : RimPort) :
    (roofPositiveFaceAdjunction Q
      (adjunctionCell (attachCell (sign Q)) attachOutside ⟨k,cylinderEnd (sign Q k) e p⟩)).val =
      rootBlock Q (FiniteKinkPlumbing.outsideInclusion (sign Q)
        (FiniteKinkPorts.outsidePort ⟨(k,e),rimPortToTorus p⟩)) :=
  congrArg (rootBlock Q) (positiveBoundaryAdjunction_end (sign Q) k e p)

variable {Q : LevelTree} {J : Input Q}

def longitudeInAdjunction (D : Radii J) (a : PortIndex Q 0) : C(loopCircle, PositiveAdjunction (sign Q)) :=
  ⟨fun θ => (roofPositiveFaceAdjunction Q).symm (rootMarkedLongitude D a θ),
    (roofPositiveFaceAdjunction Q).symm.continuous.comp (rootMarkedLongitude D a).continuous⟩

theorem longitudeInAdjunction_marked (D : Radii J) (a : PortIndex Q 0) (θ : loopCircle) :
    (roofPositiveFaceAdjunction Q (longitudeInAdjunction D a θ)).val =
      parentIn (seam Q a).val (attach (seam Q a).val (parentLongitudeParameter a θ)) := by
  change (roofPositiveFaceAdjunction Q ((roofPositiveFaceAdjunction Q).symm (rootMarkedLongitude D a θ))).val = _
  rw [Homeomorph.apply_symm_apply]
  exact B7RoofCover.rootMarkedLongitude_parent D a θ

end Poincare4D.B7PositiveRoot
