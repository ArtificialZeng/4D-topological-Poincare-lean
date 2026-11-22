import B7ActualSingleLongitudeQuotient
import Lean

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval
open scoped ContinuousMap
open Poincare4D B7RoofCover
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open B7Roof (positiveFace)
open B7Parent (parentIn attach)
open DifferentialGeometry.Topology (loopCircle)
open DifferentialGeometry.Topology.VanKampen

section
variable {Q : LevelTree} {J : Input Q} (D : Radii J) (a : PortIndex Q 0)

#check (torusPhaseRead_anchor D a : torusPhaseRead a (markedAnchor D a) = 0)
#check (pushToParentLongitude D a :
  (subsetMap (torus_in_face D a)).HomotopyRel
    ((rootMarkedLongitude D a).comp (torusPhaseRead a)) {markedAnchor D a})
#check (rootMarkedLongitude_parent D a : ∀ θ : loopCircle,
  (rootMarkedLongitude D a θ).val =
    parentIn (seam Q a).val (attach (seam Q a).val (parentLongitudeParameter a θ)))
#check (rootMarkedLongitudeLoop_parent D a : ∀ t : I,
  (rootMarkedLongitudeLoop D a t).val = parentIn (seam Q a).val
    (attach (seam Q a).val (parentLongitudeParameter a ((t : ℝ) : loopCircle))))

#check (leftTorusPi1_throughLongitude D a :
  ∀ p : Path (markedAnchor D a) (markedAnchor D a),
    (principalRetraction D).pi1Equiv (leftTorusLeg D a (markedAnchor D a))
      (FundamentalGroup.map (leftTorusLeg D a) (markedAnchor D a) (FundamentalGroup.fromPath ⟦p⟧)) =
    FundamentalGroup.mapOfEq (rootMarkedLongitude D a)
      ((rootMarkedLongitude_zero D a).trans (parentLongitudeAnchor_readBase D a))
      (FundamentalGroup.mapOfEq (torusPhaseRead a) (torusPhaseRead_anchor D a)
        (FundamentalGroup.fromPath ⟦p⟧)))

variable (F : Set (PortIndex Q 0)) (ha : a ∉ F)

#check (stepRootFaceIn_anchor D F a :
  stepRootFaceIn D F a ((subsetMap (torus_in_face D a)) (markedAnchor D a)) =
    leftBasepoint (stepLeft D F a) (stepAnchor D F a) (stepAnchor_mem D F a).1)
#check (stepLongitudeLoop_parent D F a : ∀ t : I,
  (stepLongitudeLoop D F a t).val.val = parentIn (seam Q a).val
    (attach (seam Q a).val (parentLongitudeParameter a ((t : ℝ) : loopCircle))))
#check (stepLeftThroughLongitude D F a ha :
  (interToLeft (stepLeft D F a) (stepRight D F a)).HomotopyRel
    ((stepMarkedLongitude D F a).comp (stepLongitudePhase D F a ha))
    {overlapBasepoint (stepLeft D F a) (stepRight D F a) (stepAnchor D F a) (stepAnchor_mem D F a)})
#check (stepLeftArrow_throughLongitude D F a ha :
  (fundamentalGroupInterToLeft (stepLeft D F a) (stepRight D F a)
    (stepAnchor D F a) (stepAnchor_mem D F a)).hom =
    (stepLongitudePi1 D F a).comp (stepPhasePi1 D F a ha))
#check (stepLeftArrow_range D F a ha :
  range (stepLeftArrow D F a).hom = (Subgroup.zpowers (stepLongitudeClass D F a) : Set (StepLeftGroup D F a)))
#check (stepLeftNormalClosure_eq_longitude D F a ha :
  Subgroup.normalClosure (range (stepLeftArrow D F a).hom) =
    Subgroup.normalClosure ({stepLongitudeClass D F a} : Set (StepLeftGroup D F a)))
#check (actualSingleLongitudeEquiv D F a ha :
  FundamentalGroup ↥(stepSpace D F a) (stepAnchor D F a) ≃* Monoid.CoprodI (LongitudeFactors D F a))
#check stepLeftArrow_throughRootFace D F a ha
#check stepLongitudeClass_in_face D F a
#check actualSingleLongitude_left D F a ha
#check actualSingleLongitude_right D F a ha
#check markedLongitude_original_killed
end

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut owned := #[]
  for mod in #[`B7LongitudeCircle, `B7ActualParentLongitude, `B7ActualParentLongitudeRead,
      `B7ActualLeftLongitudeStep, `B7ActualLeftLongitudeRelator, `B7ActualSingleLongitudeQuotient] do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  let ns := `Poincare4D.B7RoofCover
  for n in #[`rootMarkedLongitude_parent, `pushToParentLongitude, `leftTorusPi1_throughLongitude,
      `stepLeftThroughLongitude, `stepLeftArrow_throughLongitude, `stepPhasePi1_surjective,
      `stepLeftArrow_range, `stepLeftNormalClosure_eq_longitude, `markedLongitude_original_killed,
      `stepLeftArrow_throughRootFace, `stepLongitudeClass_in_face,
      `actualSingleLongitudeEquiv, `actualSingleLongitude_left, `actualSingleLongitude_right] do
    unless owned.contains (ns ++ n) do throwError "Missing owned result {n}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden owned declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden transitive axioms for {n}: {axs}"
  let provenance := #[
    (`Poincare4D.B7RoofCover.markedTorus_parent, `B7RoofVanKampen),
    (`Poincare4D.B7RoofCover.torus_in_face, `B7RoofVanKampen),
    (`Poincare4D.B7RoofCover.portPushout, `B7RoofVanKampen),
    (`Poincare4D.B7RoofCover.ambientToJointPi1, `B7RoofVanKampen),
    (`Poincare4D.B7RoofCover.commonRoofWhisker, `B7RoofVanKampen),
    (`Poincare4D.B7RoofCover.leftTorusPi1, `B7RoofTorusRead),
    (`Poincare4D.B7RoofCover.markedTorusHomeo_center, `B7ActualChildTorusGeometry),
    (`Poincare4D.B7RoofCover.normalTorusMotion_coordinates, `B7ActualChildTorusNull),
    (`Poincare4D.B7RoofCover.normalTorusMotion_anchor, `B7ActualChildTorusNull),
    (`Poincare4D.B7RoofCover.stepRightArrow_eq_one, `B7ActualChildTorusStep),
    (`Poincare4D.B7RoofCover.projectStepTorus_base, `B7ActualChildTorusStep),
    (`Poincare4D.B7RoofCover.actualStepQuotientEquiv, `B7ActualStepQuotient),
    (`DifferentialGeometry.Topology.VanKampen.fundamentalGroupInterToLeft,
      `DifferentialGeometry.Topology.VanKampen.Based),
    (`Poincare4D.B7RoofCover.exists_zpow_fundamentalGroup_loopCircle, `B7LongitudeCircle)]
  for (n, supplier) in provenance do
    let some i := env.getModuleIdxFor? n | throwError "Missing supplier {n}"
    unless env.header.moduleNames[i.toNat]! == supplier do
      throwError "Wrong source module for {n}, expected {supplier}"
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axs : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Missing dependency {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Forbidden safety flag in dependency {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Forbidden axiom in closure {n}"
        axs := axs.insert n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  for (n, _) in provenance do
    unless seen.contains n do throwError "Required dependency absent from closure: {n}"
  unless allowed.all axs.contains do throwError "Unexpected closure axiom set {axs.toArray}"
  logInfo m!"B7_ACTUAL_LEFT_LONGITUDE_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axs.toArray}"

#print axioms Poincare4D.B7RoofCover.leftTorusPi1_throughLongitude
#print axioms Poincare4D.B7RoofCover.stepLeftArrow_throughLongitude
#print axioms Poincare4D.B7RoofCover.stepLeftNormalClosure_eq_longitude
#print axioms Poincare4D.B7RoofCover.actualSingleLongitudeEquiv
#print axioms Poincare4D.B7RoofCover.markedLongitude_original_killed
