import MultiportNDRRaw
import Lean
set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let main ← getConstInfo `Poincare4D.ActualMultiportCoreNDR.actualMultiportCoreNDRTarget_holds
    let raw ← getConstInfo `Poincare4D.ActualMultiportCoreNDR.raw_actualMultiportCoreNDRTarget
    unless ← Meta.isDefEq main.type raw.type do throwError "Raw target mismatch"
    unless ← Meta.isDefEq main.type (mkConst `Poincare4D.ActualMultiportCoreNDR.actualMultiportCoreNDRTarget) do
      throwError "Frozen target mismatch"
  liftTermElabM do
    let main ← getConstInfo `Poincare4D.ActualMultiportCoreNDR.actualMultiportBlockCollapseTarget_holds
    let raw ← getConstInfo `Poincare4D.ActualMultiportCoreNDR.raw_actualMultiportBlockCollapseTarget
    unless ← Meta.isDefEq main.type raw.type do throwError "Raw target mismatch"
    unless ← Meta.isDefEq main.type (mkConst `Poincare4D.ActualMultiportCoreNDR.actualMultiportBlockCollapseTarget) do
      throwError "Frozen target mismatch"
  let env := (← getEnv).setExporting false
  let required : Array Name := #[`MultiportNDRTarget, `MultiportNDRGeometry, `MultiportNDRAssembly, `MultiportNDRPorts, `MultiportNDRMain, `MultiportNDRResidents, `MultiportBlockTarget, `MultiportBlockCore, `MultiportNDRRaw]
  let owned := required ++ #[`AuditMultiportNDR]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let mut privateCount := 0
  let mut generatedCount := 0
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditMultiportNDR
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration: {n}"
      counts := counts.insert m (counts.getD m 0 + 1)
      total := total + 1
      if isPrivateName n then privateCount := privateCount + 1
      if n.isInternalDetail then generatedCount := generatedCount + 1
      liftIO <| IO.println s!"AUDIT\t{m}\t{n}\tprivate={isPrivateName n}\tgenerated={n.isInternalDetail}\t{axs}"
  for name in required do
    if counts.getD name 0 == 0 then throwError "Empty owned module: {name}"
    liftIO <| IO.println s!"MODULE\t{name}\t{counts.getD name 0}"
  liftIO <| IO.println s!"ALL\t{total}\tPRIVATE\t{privateCount}\tGENERATED\t{generatedCount}"
  liftIO <| IO.println "ACTUAL_MULTIPORT_CORE_NDR_FULL_RAW_STD3_SAFETY_PASS"
