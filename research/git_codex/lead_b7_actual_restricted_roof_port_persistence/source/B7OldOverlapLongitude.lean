import B7ActualLeftLongitudeStep
import B7PortPathTransport

/-! The original port overlap retracts through its actual solid torus to the marked longitude. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7RoofCover

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open DifferentialGeometry.Topology (loopCircle)
open GlobalPlumbingCore (normalZero)

variable {Q : LevelTree} {J : Input Q} (D : Radii J)
variable (F : Set (PortIndex Q 0)) (a : PortIndex Q 0)

private def liftOldOverlap :
    C(↥(principal D ∩ childOpen D a), StepOverlap D F a) :=
  ⟨fun x =>
    let h : x.val ∈ joinedPart D F ∩ childOpen D a :=
      ⟨Or.inl x.property.1, x.property.2⟩
    ⟨⟨x.val, Or.inr h.2⟩, h⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩

private def oldOverlapToTorus (ha : a ∉ F) :
    (ContinuousMap.id (StepOverlap D F a)).HomotopyRel
      ((includeTorusInStepOverlap D F a).comp (projectStepTorus D F a ha))
      {stepOverlapBase D F a} where
  toFun p :=
    liftOldOverlap D F a ((overlapRetraction D a).motion
      (p.1, forgetStepOverlap D F a ha p.2))
  continuous_toFun := (liftOldOverlap D F a).continuous.comp
    ((overlapRetraction D a).motion.continuous.comp
      (continuous_fst.prodMk ((forgetStepOverlap D F a ha).continuous.comp continuous_snd)))
  map_zero_left x := by
    change liftOldOverlap D F a
      ((overlapRetraction D a).motion (0, forgetStepOverlap D F a ha x)) = _
    rw [(overlapRetraction D a).zero]
    exact Subtype.ext (Subtype.ext rfl)
  map_one_left x := by
    change liftOldOverlap D F a
      ((overlapRetraction D a).motion (1, forgetStepOverlap D F a ha x)) = _
    exact Subtype.ext (Subtype.ext rfl)
  prop' t x hx := by
    obtain rfl : x = stepOverlapBase D F a := hx
    have hm : (forgetStepOverlap D F a ha (stepOverlapBase D F a)).val ∈ torus Q a :=
      joint_mem_torus D a
    change liftOldOverlap D F a
      ((overlapRetraction D a).motion (t, forgetStepOverlap D F a ha (stepOverlapBase D F a))) = _
    rw [(overlapRetraction D a).fixed t _ hm]
    exact Subtype.ext (Subtype.ext rfl)

private def oldTorusToLongitude (ha : a ∉ F) :
    ((includeTorusInStepOverlap D F a).comp (projectStepTorus D F a ha)).HomotopyRel
      ((stepLongitudeSection D F a).comp (stepLongitudePhase D F a ha))
      {stepOverlapBase D F a} where
  toFun p := includeTorusInStepOverlap D F a
    (normalTorusMotion a (p.1, projectStepTorus D F a ha p.2))
  continuous_toFun := (includeTorusInStepOverlap D F a).continuous.comp
    ((normalTorusMotion a).continuous.comp
      (continuous_fst.prodMk ((projectStepTorus D F a ha).continuous.comp continuous_snd)))
  map_zero_left x := by
    change includeTorusInStepOverlap D F a
      (normalTorusMotion a (0, projectStepTorus D F a ha x)) = _
    obtain ⟨p, hp⟩ := (markedTorusHomeo a).surjective (projectStepTorus D F a ha x)
    change _ = includeTorusInStepOverlap D F a (projectStepTorus D F a ha x)
    rw [← hp, normalTorusMotion_coordinates, shrinkNormal_zero]
  map_one_left x := by
    change includeTorusInStepOverlap D F a
      (normalTorusMotion a (1, projectStepTorus D F a ha x)) = _
    obtain ⟨p, hp⟩ := (markedTorusHomeo a).surjective (projectStepTorus D F a ha x)
    change _ = includeTorusInStepOverlap D F a
      (longitudeTorusSection a (torusPhaseRead a (projectStepTorus D F a ha x)))
    rw [← hp, normalTorusMotion_coordinates, shrinkNormal_one]
    change _ = includeTorusInStepOverlap D F a (markedTorusHomeo a (parentLongitudeParameter a
      (FiniteOuterCoordinates.circleCoordinate _ (((markedTorusHomeo a).symm
        (markedTorusHomeo a p)).1))))
    rw [Homeomorph.symm_apply_apply]
    unfold parentLongitudeParameter
    rw [Homeomorph.symm_apply_apply]
  prop' t x hx := by
    obtain rfl : x = stepOverlapBase D F a := hx
    change includeTorusInStepOverlap D F a
      (normalTorusMotion a (t, projectStepTorus D F a ha (stepOverlapBase D F a))) = _
    rw [projectStepTorus_base, normalTorusMotion_anchor]
    change _ = includeTorusInStepOverlap D F a (projectStepTorus D F a ha (stepOverlapBase D F a))
    rw [projectStepTorus_base]

def oldOverlapThroughLongitude (ha : a ∉ F) :
    (ContinuousMap.id (StepOverlap D F a)).HomotopyRel
      ((stepLongitudeSection D F a).comp (stepLongitudePhase D F a ha))
      {stepOverlapBase D F a} :=
  (oldOverlapToTorus D F a ha).trans (oldTorusToLongitude D F a ha)

private theorem map_identity_apply {X : Type} [TopologicalSpace X] {x : X}
    (y : FundamentalGroup X x) :
    FundamentalGroup.map (ContinuousMap.id X) x y = y := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath y)
  have hy : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = y :=
    congrArg FundamentalGroup.fromPath hp
  rw [← hy]
  rfl

/-- Every old overlap class comes from the actual common longitude. -/
theorem oldOverlap_longitude_surjective (ha : a ∉ F) :
    Function.Surjective (FundamentalGroup.mapOfEq (stepLongitudeSection D F a)
      (stepLongitudeSection_zero D F a)) := by
  intro y
  let hphase := stepLongitudePhase_base D F a ha
  let hsection := stepLongitudeSection_zero D F a
  let hcomp := (congrArg (stepLongitudeSection D F a) hphase).trans hsection
  refine ⟨FundamentalGroup.mapOfEq (stepLongitudePhase D F a ha) hphase y, ?_⟩
  have H := mapOfEq_eq_of_basedHomotopy rfl hcomp (oldOverlapThroughLongitude D F a ha)
  rw [fundamentalGroup_mapOfEq_comp (stepLongitudePhase D F a ha) (stepLongitudeSection D F a)
    hphase hsection] at H
  have he := DFunLike.congr_fun H y
  change FundamentalGroup.mapOfEq (ContinuousMap.id (StepOverlap D F a)) _ y = _ at he
  rw [B7RestrictedPort.mapOfEq_same] at he
  exact he.symm.trans (map_identity_apply y)

end Poincare4D.B7RoofCover
