import NativeBoundarySourceControlRaw
import NativeBoundarySourceControlResident
import Lean
set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let main ← getConstInfo `Poincare4D.ActualNativeBoundarySourceControl.nativeBoundarySourceControlTarget_holds
    let raw ← getConstInfo `Poincare4D.ActualNativeBoundarySourceControl.actual_native_boundary_source_control
    unless ← Meta.isDefEq main.type (← Meta.mkConstWithFreshMVarLevels
      `Poincare4D.ActualNativeBoundarySourceControl.nativeBoundarySourceControlTarget) do
      throwError "Main has extra hypotheses"
    unless ← Meta.isDefEq main.type raw.type do
      throwError "Literal raw target differs"
  let env := (← getEnv).setExporting false
  let required : Array Name := #[`NativeBoundarySourceControlTarget, `NativeBoundarySourceControlCore, `NativeBoundarySourceControlRaw, `NativeBoundarySourceControlResident]
  let owned := required ++ #[`NativeBoundarySourceControlMain, `AuditNativeBoundarySourceControl]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let mut privateCount := 0
  let mut generatedCount := 0
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditNativeBoundarySourceControl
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
  liftIO <| IO.println "ACTUAL_NATIVE_BOUNDARY_SOURCE_CONTROL_EXACT_RAW_STD3_SAFETY_PASS"
  liftIO <| IO.println "SAME_NATIVE_DISK_AND_ORIGINAL_SOURCE_INVERSE_PATCH_INSIDE_P"
