import B7ActualParentLongitudeRead

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set unitInterval Topology
open scoped ContinuousMap
namespace Poincare4D.B7RoofCover

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open B7Roof (positiveFace)
open B7Parent (parentIn attach)
open Row4Design (branchSet)
open DifferentialGeometry.Topology (loopCircle)
open DifferentialGeometry.Topology.VanKampen

variable {Q : LevelTree} {J : Input Q} (D : Radii J)
variable (F : Set (PortIndex Q 0)) (a : PortIndex Q 0)

abbrev StepLeft := ↥(stepLeft D F a)
abbrev stepLeftBase := leftBasepoint (stepLeft D F a) (stepAnchor D F a) (stepAnchor_mem D F a).1
abbrev stepInterLeft := interToLeft (stepLeft D F a) (stepRight D F a)

def insertStepPrincipal : C(↥(principal D),StepLeft D F a) :=
  ⟨fun x => ⟨⟨x.val,Or.inl (Or.inl x.property)⟩,Or.inl x.property⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩

def stepRootFaceIn : C(↥(positiveFace Q),StepLeft D F a) :=
  (insertStepPrincipal D F a).comp (principalRetraction D).inclusion

theorem stepRootFaceIn_anchor :
    stepRootFaceIn D F a (parentLongitudeAnchor D a) = stepLeftBase D F a := rfl

def stepMarkedLongitude : C(loopCircle,StepLeft D F a) :=
  (stepRootFaceIn D F a).comp (rootMarkedLongitude D a)

theorem stepMarkedLongitude_zero :
    stepMarkedLongitude D F a 0 = stepLeftBase D F a :=
  (congrArg (stepRootFaceIn D F a) (rootMarkedLongitude_zero D a)).trans
    (stepRootFaceIn_anchor D F a)

theorem stepMarkedLongitude_parent (θ : loopCircle) :
    (stepMarkedLongitude D F a θ).val.val =
      parentIn (seam Q a).val (attach (seam Q a).val (parentLongitudeParameter a θ)) :=
  rootMarkedLongitude_parent D a θ

def stepLongitudeLoop : Path (stepLeftBase D F a) (stepLeftBase D F a) :=
  (circleGeneratorPath.map (stepMarkedLongitude D F a).continuous).cast
    (stepMarkedLongitude_zero D F a).symm (stepMarkedLongitude_zero D F a).symm

theorem stepLongitudeLoop_parent (t : I) :
    (stepLongitudeLoop D F a t).val.val =
      parentIn (seam Q a).val (attach (seam Q a).val
        (parentLongitudeParameter a ((t : ℝ) : loopCircle))) :=
  stepMarkedLongitude_parent D F a ((t : ℝ) : loopCircle)

def stepLongitudePhase (ha : a ∉ F) : C(StepOverlap D F a,loopCircle) :=
  (torusPhaseRead a).comp (projectStepTorus D F a ha)

theorem stepLongitudePhase_base (ha : a ∉ F) :
    stepLongitudePhase D F a ha (stepOverlapBase D F a) = 0 :=
  (congrArg (torusPhaseRead a) (projectStepTorus_base D F a ha)).trans
    (torusPhaseRead_anchor D a)

private def leftOverlapMotion (ha : a ∉ F) : C(I × StepOverlap D F a, StepLeft D F a) :=
  let i := subsetMap (inter_subset_left : principal D ∩ childOpen D a ⊆ principal D)
  (insertStepPrincipal D F a).comp
    (i.comp ((overlapRetraction D a).motion.comp
      ⟨fun p => (p.1,forgetStepOverlap D F a ha p.2),
        continuous_fst.prodMk ((forgetStepOverlap D F a ha).continuous.comp continuous_snd)⟩))

private def overlapToPrincipal (ha : a ∉ F) : C(StepOverlap D F a, ↥(principal D)) :=
  (leftTorusLeg D a).comp (projectStepTorus D F a ha)

def stepPushToTorusLeft (ha : a ∉ F) :
    (stepInterLeft D F a).HomotopyRel
      ((insertStepPrincipal D F a).comp (overlapToPrincipal D F a ha)) {stepOverlapBase D F a} where
  toContinuousMap := leftOverlapMotion D F a ha
  map_zero_left x := by
    change insertStepPrincipal D F a
      (subsetMap (inter_subset_left : principal D ∩ childOpen D a ⊆ principal D)
        ((overlapRetraction D a).motion (0,forgetStepOverlap D F a ha x))) = _
    rw [(overlapRetraction D a).zero]
    rfl
  map_one_left x := rfl
  prop' t x hx := by
    have hm : (forgetStepOverlap D F a ha x).val ∈ torus Q a := by
      obtain rfl : x = stepOverlapBase D F a := hx
      exact joint_mem_torus D a
    change insertStepPrincipal D F a
      (subsetMap (inter_subset_left : principal D ∩ childOpen D a ⊆ principal D)
        ((overlapRetraction D a).motion (t,forgetStepOverlap D F a ha x))) = _
    rw [(overlapRetraction D a).fixed t _ hm]
    rfl

private def leftAfterRootRetraction (ha : a ∉ F) : C(StepOverlap D F a, StepLeft D F a) :=
  (stepRootFaceIn D F a).comp ((parentTorusIn D a).comp (projectStepTorus D F a ha))

def stepPushToRootFace (ha : a ∉ F) :
    ((insertStepPrincipal D F a).comp (overlapToPrincipal D F a ha)).HomotopyRel
      (leftAfterRootRetraction D F a ha) {stepOverlapBase D F a} where
  toFun := fun x => insertStepPrincipal D F a
    ((principalRetraction D).motion (x.1,overlapToPrincipal D F a ha x.2))
  continuous_toFun := (insertStepPrincipal D F a).continuous.comp
    ((principalRetraction D).motion.continuous.comp
      (continuous_fst.prodMk ((overlapToPrincipal D F a ha).continuous.comp continuous_snd)))
  map_zero_left x := by
    change insertStepPrincipal D F a ((principalRetraction D).motion (0,overlapToPrincipal D F a ha x)) = _
    rw [(principalRetraction D).zero]
    rfl
  map_one_left x := by
    exact congrArg (fun f : C(↥(torus Q a),↥(positiveFace Q)) =>
      stepRootFaceIn D F a (f (projectStepTorus D F a ha x))) (leftTorusLeg_retract D a)
  prop' t x hx := by
    obtain rfl : x = stepOverlapBase D F a := hx
    have hp : (overlapToPrincipal D F a ha (stepOverlapBase D F a)).val ∈ positiveFace Q := by
      change (projectStepTorus D F a ha (stepOverlapBase D F a)).val ∈ positiveFace Q
      rw [projectStepTorus_base]
      exact torus_in_face D a (markedAnchor D a).property
    exact congrArg (insertStepPrincipal D F a)
      ((principalRetraction D).fixed t _ hp)

private def stepPushNormals (ha : a ∉ F) :
    (leftAfterRootRetraction D F a ha).HomotopyRel
      ((stepMarkedLongitude D F a).comp (stepLongitudePhase D F a ha))
      {stepOverlapBase D F a} where
  toFun := fun x => stepRootFaceIn D F a
    (pushToParentLongitude D a (x.1,projectStepTorus D F a ha x.2))
  continuous_toFun := (stepRootFaceIn D F a).continuous.comp
    ((pushToParentLongitude D a).continuous.comp
      (continuous_fst.prodMk ((projectStepTorus D F a ha).continuous.comp continuous_snd)))
  map_zero_left x := congrArg (stepRootFaceIn D F a)
    ((pushToParentLongitude D a).apply_zero (projectStepTorus D F a ha x))
  map_one_left x := congrArg (stepRootFaceIn D F a)
    ((pushToParentLongitude D a).apply_one (projectStepTorus D F a ha x))
  prop' t x hx := by
    obtain rfl : x = stepOverlapBase D F a := hx
    have hp : projectStepTorus D F a ha (stepOverlapBase D F a) ∈ ({markedAnchor D a} : Set ↥(torus Q a)) :=
      projectStepTorus_base D F a ha
    exact congrArg (stepRootFaceIn D F a) ((pushToParentLongitude D a).eq_fst t hp)

/-- The exact original left inclusion, factored through the full marked phase
in the actual positive root face, by a homotopy fixing the same joint. -/
def stepLeftThroughLongitude (ha : a ∉ F) :
    (stepInterLeft D F a).HomotopyRel
      ((stepMarkedLongitude D F a).comp (stepLongitudePhase D F a ha))
      {stepOverlapBase D F a} :=
  ((stepPushToTorusLeft D F a ha).trans (stepPushToRootFace D F a ha)).trans
    (stepPushNormals D F a ha)

def includeTorusInStepOverlap : C(↥(torus Q a), StepOverlap D F a) := by
  have left (x : ↥(torus Q a)) : x.val ∈ joinedPart D F :=
    Or.inl (Or.inl (torus_in_face D a x.property))
  have right (x : ↥(torus Q a)) : x.val ∈ childOpen D a :=
    Or.inl (torus_in_branch D a x.property)
  exact ⟨fun x => ⟨⟨x.val,Or.inl (left x)⟩,⟨left x,right x⟩⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩

theorem projectStepTorus_section (ha : a ∉ F) (x : ↥(torus Q a)) :
    projectStepTorus D F a ha (includeTorusInStepOverlap D F a x) = x :=
  (overlapRetraction D a).retract_inclusion x

def stepLongitudeSection : C(loopCircle, StepOverlap D F a) :=
  (includeTorusInStepOverlap D F a).comp (longitudeTorusSection a)

theorem stepLongitudeSection_zero : stepLongitudeSection D F a 0 = stepOverlapBase D F a := by
  change includeTorusInStepOverlap D F a (longitudeTorusSection a 0) = _
  rw [longitudeTorusSection_zero D a]
  rfl

theorem stepLongitudePhase_section (ha : a ∉ F) (θ : loopCircle) :
    stepLongitudePhase D F a ha (stepLongitudeSection D F a θ) = θ := by
  change torusPhaseRead a
    (projectStepTorus D F a ha (includeTorusInStepOverlap D F a (longitudeTorusSection a θ))) = θ
  rw [projectStepTorus_section, torusPhaseRead_section]

end Poincare4D.B7RoofCover
