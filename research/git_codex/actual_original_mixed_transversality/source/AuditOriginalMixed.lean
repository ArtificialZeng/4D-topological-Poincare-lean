import OriginalTransverseCapForget
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMixedTransversalityGate
open Poincare4D.ActualOriginalMixedTransversality
theorem gate_actual_original_inputs : originalTransverseCapPairTarget :=
  originalTransverseCapPairTarget_holds
example : originalTransverseCapReadyTarget := originalTransverseCapReadyTarget_holds
example := originalTransverseCapReady_forget
end Poincare4D.ActualOriginalMixedTransversalityGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OriginalMixedTransportTarget, `OriginalMixedTransportCore,
    `OriginalMixedPreparationTarget, `OriginalMixedPreparationCore,
    `OriginalMixedCollaredTarget, `OriginalMixedCollaredCore,
    `OriginalTransverseCapTarget, `OriginalTransverseCapCore, `OriginalTransverseCapMain,
    `OriginalTransverseCapForget, `AuditOriginalMixed]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalMixed
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted declaration {n}"
      count := count+1
      if isPrivateName n then privateCount := privateCount+1
      if n.isInternalDetail then generated := generated+1
      moduleCounts := moduleCounts.insert m (moduleCounts.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if moduleCounts.getD m 0 == 0 then throwError "Missing owned module {m}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalMixedTransversality.originalTransverseCapPairTarget_holds]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe in transitive closure: {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualOriginalControlledImmersion.originalNativeControlledImmersionTarget_holds,
    `Poincare4D.ActualImmersedOpposingCapPreparation.immersedGenericCapAvoidanceTarget_holds,
    `Poincare4D.ActualOpposingBoundaryAvoidingCap.opposingBoundaryAvoidingCapTarget_holds,
    `Poincare4D.ActualOriginalMixedTransversality.originalMixedTransportTarget_holds,
    `Poincare4D.ActualOriginalMixedTransversality.plane_mixed_surjective_of_sphere_cover,
    `Poincare4D.ActualOriginalMixedTransversality.compactOriginalPlanesTransverseTarget_holds,
    `Poincare4D.ActualOriginalMixedTransversality.collaredOriginalPlaneTransverseTarget_holds,
    `Poincare4D.ActualCrossFiniteOpenControls.finiteFixedSheetsFiniteOpenControlsTarget_holds,
    `Poincare4D.ActualCompactDiskSphereCover.compactDiskSphereCoverTarget_holds]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualOriginalMixedTransversality.originalMixedTransportTarget_holds,
        `Poincare4D.ActualOriginalMixedTransversality.originalMixedTransportTarget),
      (`Poincare4D.ActualOriginalMixedTransversality.compactOriginalPlanesTransverseTarget_holds,
        `Poincare4D.ActualOriginalMixedTransversality.compactOriginalPlanesTransverseTarget),
      (`Poincare4D.ActualOriginalMixedTransversality.collaredOriginalPlaneTransverseTarget_holds,
        `Poincare4D.ActualOriginalMixedTransversality.collaredOriginalPlaneTransverseTarget),
      (`Poincare4D.ActualOriginalMixedTransversality.originalTransverseCapReadyTarget_holds,
        `Poincare4D.ActualOriginalMixedTransversality.originalTransverseCapReadyTarget),
      (`Poincare4D.ActualOriginalMixedTransversality.originalTransverseCapPairTarget_holds,
        `Poincare4D.ActualOriginalMixedTransversality.originalTransverseCapPairTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
