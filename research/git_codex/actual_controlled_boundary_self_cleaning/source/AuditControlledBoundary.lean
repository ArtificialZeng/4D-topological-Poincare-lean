import ControlledBoundaryConsumer
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualControlledBoundarySelfCleaningGate
open Poincare4D.ActualControlledBoundarySelfCleaning
theorem gate_actual_original_inputs : controlledBoundarySelfCleaningTarget :=
  controlledBoundarySelfCleaningTarget_holds
example : controlledProtectedCurvesTarget := controlledProtectedCurvesTarget_holds
example := controlledBoundary_with_consequences
end Poincare4D.ActualControlledBoundarySelfCleaningGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ControlledProtectedCurvesTarget, `ControlledBoundarySelfTarget,
    `ControlledCurvesCore, `CircleBoundaryParameter, `ControlledBoundaryMain,
    `ControlledReplacementLaws, `ControlledBoundaryConsumer, `AuditControlledBoundary]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditControlledBoundary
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
  let mut stack : Array Name := #[`Poincare4D.ActualControlledBoundarySelfCleaning.controlledBoundary_with_consequences]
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
    `Poincare4D.ActualFiniteProtectedCurveAvoidance.exists_finite_original_curve_cover,
    `Poincare4D.ActualGenericMasterStability.genericMasterStabilityTarget_holds,
    `Poincare4D.ActualFiniteProtectedCurveAvoidance.exists_finite_curve_clean_master_parameter,
    `Poincare4D.ActualFiniteProtectedCurveAvoidance.curve_clean_of_separation_and_processed,
    `Poincare4D.ActualCrossPreparationOpenControl.eventually_compact_open_constraint_parameters,
    `Poincare4D.ActualControlledSelfTransversality.family_controlled_homotopy,
    `Poincare4D.ActualControlledBoundarySelfCleaning.controlledProtectedCurvesTarget_holds,
    `Poincare4D.ActualControlledBoundarySelfCleaning.boundaryCircle_smooth,
    `Poincare4D.ActualControlledBoundarySelfCleaning.boundaryCircle_mem_sphere,
    `Poincare4D.ActualControlledBoundarySelfCleaning.boundaryCircle_covers,
    `Poincare4D.ActualControlledBoundarySelfCleaning.controlledBoundarySelfCleaningTarget_holds,
    `Poincare4D.ActualControlledBoundarySelfCleaning.controlled_fixed_germ,
    `Poincare4D.ActualControlledBoundarySelfCleaning.controlled_fixed_value,
    `Poincare4D.ActualControlledBoundarySelfCleaning.controlled_moved_image,
    `Poincare4D.ActualControlledBoundarySelfCleaning.controlled_endpoint_images,
    `Poincare4D.ActualControlledBoundarySelfCleaning.controlled_forbidden_incidence,
    `Poincare4D.ActualControlledBoundarySelfCleaning.controlled_forbidden_germ]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualControlledBoundarySelfCleaning.controlledProtectedCurvesTarget_holds,
        `Poincare4D.ActualControlledBoundarySelfCleaning.controlledProtectedCurvesTarget),
      (`Poincare4D.ActualControlledBoundarySelfCleaning.controlledBoundarySelfCleaningTarget_holds,
        `Poincare4D.ActualControlledBoundarySelfCleaning.controlledBoundarySelfCleaningTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
