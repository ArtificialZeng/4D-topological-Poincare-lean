import NativeExitRaw
import ExitProbe
import Lean

set_option autoImplicit false
namespace Poincare4D.ActualNativeExitData
/-- Scope recorded for the actual compiler gate. -/
def reviewScope : String := "Native local ExitData and original round lower-edge ExitData with a genuine two-dimensional immersion; not clearing, embedded Whitney disk, DET, infinite Casson, handle cancellation or the original theorem."
end Poincare4D.ActualNativeExitData

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    for (target, proof, raw) in #[
      (`Poincare4D.ActualNativeExitData.nativeExitDataTarget,
       `Poincare4D.ActualNativeExitData.nativeExitDataTarget_holds,
       `Poincare4D.ActualNativeExitData.native_exit_raw),
      (`Poincare4D.ActualNativeExitData.originalRoundExitDataTarget,
       `Poincare4D.ActualNativeExitData.originalRoundExitDataTarget_holds,
       `Poincare4D.ActualNativeExitData.original_round_exit_raw)] do
      let main ← getConstInfo proof
      let lit ← getConstInfo raw
      let targetExpr ← Meta.mkConstWithFreshMVarLevels target
      let targetType ← Meta.inferType targetExpr
      let targetStatement ← Meta.forallTelescope targetType fun xs _ =>
        Meta.mkForallFVars xs (mkAppN targetExpr xs)
      unless ← Meta.isDefEq main.type targetStatement do
        throwError "Main acquired extra hypotheses: {proof}"
      unless ← Meta.isDefEq main.type lit.type do
        throwError "Literal raw target differs: {raw}"
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`NativeExitTarget, `NativeExitCore, `NativeExitMain,
    `NativeExitModel, `OriginalExitTarget, `OriginalExitCore, `OriginalExitMain,
    `NativeExitRaw, `ExitProbe, `AuditNativeExit]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  for (n, ci) in env.constants.toList do
    let mod := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditNativeExit
    if owned.contains mod then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration: {n}"
      counts := counts.insert mod (counts.getD mod 0 + 1)
      total := total + 1
      liftIO <| IO.println s!"AUDIT\t{mod}\t{n}\tprivate={isPrivateName n}\tgenerated={n.isInternalDetail}\t{axs}"
  for mod in owned do
    if counts.getD mod 0 == 0 && mod != `ExitProbe then throwError "Empty owned module: {mod}"
    liftIO <| IO.println s!"MODULE\t{mod}\t{counts.getD mod 0}"
  liftIO <| IO.println s!"ALL\t{total}"
  liftIO <| IO.println "NATIVE_EXIT_EXACT_RAW_STD3_SAFETY_PASS"
  liftIO <| IO.println "ACTUAL_EXITDATA_NOT_CLEARING_OR_ORIGINAL_THEOREM"
