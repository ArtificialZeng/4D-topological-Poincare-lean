import B7ActualStepQuotient
import Lean

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval
open scoped ContinuousMap
open Poincare4D B7RoofCover
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Row4Design (branchSet)
open DifferentialGeometry.Topology.VanKampen

section
variable {Q : LevelTree} {J : Input Q} (D : Radii J) (a : PortIndex Q 0)

#check (markedTorusHomeo_center D a :
  markedTorusHomeo a (centerParameter (seam Q a).val.count) = markedAnchor D a)
#check (normalTorusMotion_coordinates a :
  ∀ (u : I) (p : MarkParams Q a), normalTorusMotion a (u,markedTorusHomeo a p) =
    markedTorusHomeo a (p.1,shrinkNormal u p.2))
#check (normalTorusMotion_anchor D a : ∀ u : I,
  normalTorusMotion a (u,markedAnchor D a) = markedAnchor D a)
#check (childCoreDisk_boundary D a : ∀ z : MarkCircle Q a,
  childCoreDisk a (circleInChildDisk a z) = zeroLongitude D a z)
#check (childTorusNull D a :
  (subsetMap (torus_in_branch D a)).HomotopyRel
    (ContinuousMap.const ↥(torus Q a) ((subsetMap (torus_in_branch D a)) (markedAnchor D a)))
    {markedAnchor D a})

#check (rightTorusPi1_eq_one D a :
  ∀ p : Path (markedAnchor D a) (markedAnchor D a),
    (childRetraction D a).pi1Equiv (rightTorusLeg D a (markedAnchor D a))
      (FundamentalGroup.map (rightTorusLeg D a) (markedAnchor D a)
        (FundamentalGroup.fromPath ⟦p⟧)) = 1)

variable (F : Set (PortIndex Q 0)) (ha : a ∉ F)

#check (stepRightArrow_eq_one D F a ha :
  ∀ g : FundamentalGroup ↥(stepLeft D F a ∩ stepRight D F a)
      (overlapBasepoint (stepLeft D F a) (stepRight D F a) (stepAnchor D F a) (stepAnchor_mem D F a)),
    (fundamentalGroupInterToRight (stepLeft D F a) (stepRight D F a)
      (stepAnchor D F a) (stepAnchor_mem D F a)).hom g = 1)

#check (actualStepQuotientEquiv D F a ha :
  FundamentalGroup ↥(stepSpace D F a) (stepAnchor D F a) ≃*
    Monoid.CoprodI (QuotientFactors (stepLeftArrow D F a).hom
      (FundamentalGroup ↥(branchSet Q 2 a) ((subsetMap (torus_in_branch D a)) (markedAnchor D a)))))

#check (actualStepLeftProjection_left D F a ha :
  ∀ x : StepLeftGroup D F a,
    actualStepLeftProjection D F a ha ((stepLeftAmbient D F a).hom x) =
      QuotientGroup.mk' (Subgroup.normalClosure (range (stepLeftArrow D F a).hom)) x)

#check (actualStepLeftProjection_right D F a ha :
  ∀ x : StepRightGroup D F a,
    actualStepLeftProjection D F a ha ((stepRightAmbient D F a).hom x) = 1)
#check actualStepQuotient_left D F a ha
#check actualStepQuotient_right D F a ha
#check wordsToOriginal_right
end

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut owned := #[]
  for mod in #[`B7ActualChildTorusGeometry, `B7ActualChildTorusNull, `B7ActualChildTorusStep,
      `B7TrivialLegPushout, `B7ActualStepQuotient] do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  let ns := `Poincare4D.B7RoofCover
  for n in #[`markedTorusHomeo_center, `childCoreDisk_boundary, `childTorusNull, `rightTorusPi1_eq_one,
      `stepRightNull, `stepRightArrow_eq_one, `quotientFreeProductIso, `actualStepQuotientEquiv,
      `actualStepQuotient_left, `actualStepQuotient_right, `actualStepLeftProjection_left,
      `actualStepLeftProjection_right, `wordsToOriginal_right] do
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
    (`Poincare4D.B7RoofCover.markedTorusHomeo, `B7RoofVanKampen),
    (`Poincare4D.B7RoofCover.markedTorus_parent, `B7RoofVanKampen),
    (`Poincare4D.B7RoofCover.portPushout, `B7RoofVanKampen),
    (`Poincare4D.B7RoofCover.commonRoofWhisker, `B7RoofVanKampen),
    (`Poincare4D.B7RoofCover.ambientToJointPi1, `B7RoofVanKampen),
    (`Poincare4D.B7RoofCover.rightTorusPi1, `B7RoofTorusRead),
    (`Poincare4D.B7RoofCover.markedAnchor, `B7RoofTorusRead),
    (`Poincare4D.B7UpperAccess.joint, `B7UpperAccessTarget),
    (`Poincare4D.FiniteCorrectedOuterMark.correctedMark_center,
      `Poincare4D.FiniteCorrectedOuterMark),
    (`Poincare4D.FiniteKinkCore.core_outerCircle, `Poincare4D.FiniteKinkCore),
    (`DifferentialGeometry.Topology.VanKampen.fundamentalGroupInterToRight,
      `DifferentialGeometry.Topology.VanKampen.Based)]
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
  logInfo m!"B7_ACTUAL_CHILD_TORUS_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axs.toArray}"

#print axioms Poincare4D.B7RoofCover.childTorusNull
#print axioms Poincare4D.B7RoofCover.rightTorusPi1_eq_one
#print axioms Poincare4D.B7RoofCover.stepRightArrow_eq_one
#print axioms Poincare4D.B7RoofCover.actualStepQuotientEquiv
#print axioms Poincare4D.B7RoofCover.wordsToOriginal_right
