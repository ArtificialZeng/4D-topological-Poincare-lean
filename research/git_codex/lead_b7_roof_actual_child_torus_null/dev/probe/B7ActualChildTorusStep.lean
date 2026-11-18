import B7ActualChildTorusNull

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval CategoryTheory
open scoped ContinuousMap
namespace Poincare4D.B7RoofCover

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open DifferentialGeometry.Topology.VanKampen

variable {Q : LevelTree} {J : Input Q} (D : Radii J)
variable (F : Set (PortIndex Q 0)) (a : PortIndex Q 0)

abbrev StepOverlap := ↥(stepLeft D F a ∩ stepRight D F a)
abbrev StepRight := ↥(stepRight D F a)
abbrev stepOverlapBase := overlapBasepoint (stepLeft D F a) (stepRight D F a)
  (stepAnchor D F a) (stepAnchor_mem D F a)
abbrev stepRightBase := rightBasepoint (stepRight D F a) (stepAnchor D F a) (stepAnchor_mem D F a).2

def forgetStepOverlap (ha : a ∉ F) : C(StepOverlap D F a, ↥(principal D ∩ childOpen D a)) :=
  ⟨fun x => ⟨x.val.val, (joined_inter_child D F a ha) ▸
    (show x.val.val ∈ joinedPart D F ∩ childOpen D a from x.property)⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

def insertStepRight : C(↥(childOpen D a),StepRight D F a) :=
  ⟨fun x => ⟨⟨x.val,Or.inr x.property⟩,x.property⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩

def projectStepTorus (ha : a ∉ F) : C(StepOverlap D F a, ↥(torus Q a)) :=
  (overlapRetraction D a).retract.comp (forgetStepOverlap D F a ha)

theorem projectStepTorus_base (ha : a ∉ F) :
    projectStepTorus D F a ha (stepOverlapBase D F a) = markedAnchor D a :=
  (overlapRetraction D a).retract_inclusion (markedAnchor D a)

abbrev stepInterRight := interToRight (stepLeft D F a) (stepRight D F a)

private def stepOverlapMotion (ha : a ∉ F) :
    C(I × StepOverlap D F a, StepRight D F a) :=
  let i := subsetMap (inter_subset_right : principal D ∩ childOpen D a ⊆ childOpen D a)
  (insertStepRight D F a).comp
    (i.comp ((overlapRetraction D a).motion.comp
      ⟨fun p => (p.1,forgetStepOverlap D F a ha p.2),
        continuous_fst.prodMk ((forgetStepOverlap D F a ha).continuous.comp continuous_snd)⟩))

private def interRightAfterRetraction (ha : a ∉ F) :
    C(StepOverlap D F a, StepRight D F a) :=
  (insertStepRight D F a).comp
    ((rightTorusLeg D a).comp (projectStepTorus D F a ha))

private def stepPushToTorus (ha : a ∉ F) :
    (stepInterRight D F a).HomotopyRel (interRightAfterRetraction D F a ha) {stepOverlapBase D F a} where
  toContinuousMap := stepOverlapMotion D F a ha
  map_zero_left x := by
    change insertStepRight D F a
      (subsetMap (inter_subset_right : principal D ∩ childOpen D a ⊆ childOpen D a)
        ((overlapRetraction D a).motion (0,forgetStepOverlap D F a ha x))) = _
    rw [(overlapRetraction D a).zero]
    rfl
  map_one_left x := rfl
  prop' t x hx := by
    have hm : (forgetStepOverlap D F a ha x).val ∈ torus Q a := by
      obtain rfl : x = stepOverlapBase D F a := hx
      exact joint_mem_torus D a
    change insertStepRight D F a
      (subsetMap (inter_subset_right : principal D ∩ childOpen D a ⊆ childOpen D a)
        ((overlapRetraction D a).motion (t,forgetStepOverlap D F a ha x))) = _
    rw [(overlapRetraction D a).fixed t _ hm]
    rfl

private def stepContractTorus (ha : a ∉ F) :
    (interRightAfterRetraction D F a ha).HomotopyRel
      (ContinuousMap.const _ (stepRightBase D F a)) {stepOverlapBase D F a} := by
  let k := (insertStepRight D F a).comp (childRetraction D a).inclusion
  let g := projectStepTorus D F a ha
  let H := childTorusNull D a
  refine {
    toFun := fun x => k (H (x.1,g x.2))
    continuous_toFun := k.continuous.comp
      (H.continuous.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd)))
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }
  · intro x
    change k (H (0,g x)) = _
    rw [H.apply_zero]
    rfl
  · intro x
    change k (H (1,g x)) = _
    rw [H.apply_one]
    rfl
  · intro t x hx
    obtain rfl : x = stepOverlapBase D F a := hx
    have hg : g (stepOverlapBase D F a) ∈ ({markedAnchor D a} : Set ↥(torus Q a)) :=
      projectStepTorus_base D F a ha
    exact congrArg k (H.eq_fst t hg)

/-- The actual right inclusion in the nested roof open cover is null relative
to the original marked joint. -/
def stepRightNull (ha : a ∉ F) :
    (stepInterRight D F a).HomotopyRel
      (ContinuousMap.const _ (stepRightBase D F a)) {stepOverlapBase D F a} :=
  (stepPushToTorus D F a ha).trans (stepContractTorus D F a ha)

abbrev stepRightArrow :=
  fundamentalGroupInterToRight (stepLeft D F a) (stepRight D F a)
    (stepAnchor D F a) (stepAnchor_mem D F a)

theorem stepRightArrow_eq_one (ha : a ∉ F)
    (g : FundamentalGroup (StepOverlap D F a) (stepOverlapBase D F a)) :
    (stepRightArrow D F a).hom g = 1 := by
  have hg : (stepRightArrow D F a).hom g =
      FundamentalGroup.map (stepInterRight D F a) (stepOverlapBase D F a) g :=
    eq_of_heq (fundamentalGroup_mapOfEq_heq_map (stepInterRight D F a)
      (stepOverlapBase D F a) (stepRightBase D F a) rfl g)
  rw [hg]
  exact basedNull_map_eq_one (stepRightNull D F a ha) g

end Poincare4D.B7RoofCover
