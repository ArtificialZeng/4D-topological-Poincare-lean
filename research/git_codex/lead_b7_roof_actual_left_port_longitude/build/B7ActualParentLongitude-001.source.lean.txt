import B7ActualStepQuotient
import B7LongitudeCircle

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7RoofCover

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage)
open B7Roof (positiveFace)
open B7Parent (parentIn attach)
open GlobalPlumbingCore (normalZero)
open DifferentialGeometry.Topology (loopCircle)

variable {Q : LevelTree} {J : Input Q} (D : Radii J) (a : PortIndex Q 0)

def torusPhaseRead : C(↥(torus Q a), loopCircle) :=
  let c : C(MarkCircle Q a,loopCircle) :=
    ⟨FiniteOuterCoordinates.circleCoordinate (seam Q a).val.count,
      (FiniteOuterCoordinates.circleCoordinate (seam Q a).val.count).continuous⟩
  c.comp (torusPhase a)

def parentLongitudeParameter (θ : loopCircle) : MarkParams Q a :=
  ((FiniteOuterCoordinates.circleCoordinate (seam Q a).val.count).symm θ,normalZero)

/-- The normal-zero section of the original whole marked torus. -/
def longitudeTorusSection : C(loopCircle,↥(torus Q a)) :=
  ⟨fun θ => markedTorusHomeo a (parentLongitudeParameter a θ),
    (markedTorusHomeo a).continuous.comp
      ((FiniteOuterCoordinates.circleCoordinate (seam Q a).val.count).symm.continuous.prodMk
        continuous_const)⟩

theorem torusPhaseRead_section (θ : loopCircle) :
    torusPhaseRead a (longitudeTorusSection a θ) = θ := by
  change FiniteOuterCoordinates.circleCoordinate _ (((markedTorusHomeo a).symm
    (markedTorusHomeo a (parentLongitudeParameter a θ))).1) = θ
  rw [Homeomorph.symm_apply_apply]
  exact (FiniteOuterCoordinates.circleCoordinate _).apply_symm_apply θ

theorem torusPhaseRead_anchor : torusPhaseRead a (markedAnchor D a) = 0 := by
  rw [← markedTorusHomeo_center D a]
  exact torusPhaseRead_section a 0

theorem longitudeTorusSection_zero : longitudeTorusSection a 0 = markedAnchor D a :=
  markedTorusHomeo_center D a

abbrev parentTorusIn := subsetMap (torus_in_face D a)
abbrev parentLongitudeAnchor := parentTorusIn D a (markedAnchor D a)

def rootMarkedLongitude : C(loopCircle,↥(positiveFace Q)) :=
  (parentTorusIn D a).comp (longitudeTorusSection a)

/-- At every phase the longitude is the original explicit parent mark
at normal zero and that same phase. -/
theorem rootMarkedLongitude_parent (θ : loopCircle) :
    (rootMarkedLongitude D a θ).val =
      parentIn (seam Q a).val (attach (seam Q a).val (parentLongitudeParameter a θ)) :=
  markedTorus_parent a (parentLongitudeParameter a θ)

theorem rootMarkedLongitude_zero : rootMarkedLongitude D a 0 = parentLongitudeAnchor D a :=
  congrArg (parentTorusIn D a) (longitudeTorusSection_zero D a)

def rootMarkedLongitudeLoop : Path (parentLongitudeAnchor D a) (parentLongitudeAnchor D a) :=
  (circleGeneratorPath.map (rootMarkedLongitude D a).continuous).cast
    (rootMarkedLongitude_zero D a).symm (rootMarkedLongitude_zero D a).symm

theorem rootMarkedLongitudeLoop_parent (t : I) :
    (rootMarkedLongitudeLoop D a t).val = parentIn (seam Q a).val
      (attach (seam Q a).val (parentLongitudeParameter a ((t : ℝ) : loopCircle))) :=
  rootMarkedLongitude_parent D a ((t : ℝ) : loopCircle)

/-- The inherited linear motion on all normal parameters, read in the
original positive root face and relative to the original marked joint. -/
def pushToParentLongitude :
    (parentTorusIn D a).HomotopyRel ((rootMarkedLongitude D a).comp (torusPhaseRead a))
      {markedAnchor D a} where
  toFun := fun x => parentTorusIn D a (normalTorusMotion a x)
  continuous_toFun := (parentTorusIn D a).continuous.comp (normalTorusMotion a).continuous
  map_zero_left x := by
    obtain ⟨p,rfl⟩ := (markedTorusHomeo a).surjective x
    rw [normalTorusMotion_coordinates, shrinkNormal_zero]
  map_one_left x := by
    obtain ⟨p,rfl⟩ := (markedTorusHomeo a).surjective x
    rw [normalTorusMotion_coordinates, shrinkNormal_one]
    change parentTorusIn D a (markedTorusHomeo a (p.1,normalZero)) =
      parentTorusIn D a (markedTorusHomeo a (parentLongitudeParameter a
        (FiniteOuterCoordinates.circleCoordinate _ (((markedTorusHomeo a).symm (markedTorusHomeo a p)).1))))
    rw [Homeomorph.symm_apply_apply]
    unfold parentLongitudeParameter
    rw [Homeomorph.symm_apply_apply]
  prop' t x hx := by
    obtain rfl : x = markedAnchor D a := hx
    exact congrArg (parentTorusIn D a) (normalTorusMotion_anchor D a t)

end Poincare4D.B7RoofCover
