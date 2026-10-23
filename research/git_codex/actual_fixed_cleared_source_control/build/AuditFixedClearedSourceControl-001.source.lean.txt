import FixedClearedSourceControlRaw
import FixedClearedSourceControlProjection
import Lean
set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let main ← getConstInfo `Poincare4D.ActualFixedClearedSourceControl.fixedClearedSourceControlTarget_holds
    let raw ← getConstInfo `Poincare4D.ActualFixedClearedSourceControl.actual_fixed_cleared_source_control
    unless ← Meta.isDefEq main.type (← Meta.mkConstWithFreshMVarLevels
      `Poincare4D.ActualFixedClearedSourceControl.fixedClearedSourceControlTarget) do
      throwError "Original producer differs from frozen target or has extra hypotheses"
    unless ← Meta.isDefEq main.type raw.type do
      throwError "Expanded full raw telescope differs from the original producer"
  let env := (← getEnv).setExporting false
  let required : Array Name := #[`FixedClearedSourceControlTarget, `FixedClearedSourceControlCore, `FixedClearedSourceControlRaw, `FixedClearedSourceControlProjection]
  let owned := required ++ #[`AuditFixedClearedSourceControl]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let mut privateCount := 0
  let mut generatedCount := 0
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditFixedClearedSourceControl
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
  liftIO <| IO.println "ACTUAL_FIXED_CLEARED_SOURCE_CONTROL_RAW_STD3_SAFETY_PASS"
  liftIO <| IO.println "AUTHOR_MECHANICAL_GATE_ONLY_NOT_INDEPENDENT_SEMANTIC_ACCEPTANCE"
