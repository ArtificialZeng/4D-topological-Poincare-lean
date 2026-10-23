import StageMappingCylinderCheckpoint
import StageMappingCylinderRaw
import Lean

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let main ← getConstInfo `Poincare4D.ActualFiniteStageMappingCylinder.finiteStageMappingCylinder_zero
    let raw ← getConstInfo `Poincare4D.ActualFiniteStageMappingCylinder.heightZero_raw
    unless ← Meta.isDefEq main.type raw.type do
      throwError "Height-zero raw consumer mismatch"
  let env := (← getEnv).setExporting false
  let required : Array Name := #[`StageMappingCylinderTarget, `StageMappingCylinderRaw,
    `StageMappingCylinderGeometry, `MappingCylinderTransport, `StageMappingCylinderZeroGeometry,
    `StageMappingCylinderZero, `StageMappingCylinderSuccessorSpine, `StageMappingCylinderRays,
    `StageMappingCylinderCheckpoint, `AuditStageMappingCylinder]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let mut privateCount := 0
  let mut generatedCount := 0
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditStageMappingCylinder
    if required.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration: {n}"
      counts := counts.insert m (counts.getD m 0 + 1)
      total := total + 1
      if isPrivateName n then privateCount := privateCount + 1
      if n.isInternalDetail then generatedCount := generatedCount + 1
      liftIO <| IO.println s!"AUDIT\t{m}\t{n}\tprivate={isPrivateName n}\tgenerated={n.isInternalDetail}\t{axs}"
  for m in required do
    if counts.getD m 0 == 0 && m != `AuditStageMappingCylinder then
      throwError "Empty owned mathematical module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{counts.getD m 0}"
  liftIO <| IO.println s!"ALL\t{total}\tPRIVATE\t{privateCount}\tGENERATED\t{generatedCount}"
  liftIO <| IO.println "PARTIAL_ZERO_AND_FINITE_GEOMETRY_STD3_SAFETY_RAW_PASS; FULL_ALL_HEIGHT_TARGET_OPEN"
