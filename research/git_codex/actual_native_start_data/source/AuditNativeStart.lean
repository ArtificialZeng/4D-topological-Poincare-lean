import NativeStartRaw
import Lean

set_option autoImplicit false
namespace Poincare4D.ActualNativeStartData
def reviewScope : String := "Actual unchanged CellBoundary3 atlas, genuine E2-to-complex model transport, and original StartData at actual mixed hits. Disk value/range matching is explicit; ExitData and complete finite clearing are separate."
end Poincare4D.ActualNativeStartData

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let main ← getConstInfo `Poincare4D.ActualNativeStartData.actualNativeStartDataTarget_holds
    unless main.type == mkConst `Poincare4D.ActualNativeStartData.actualNativeStartDataTarget do
      throwError "Main is not the unchanged target or has extra parameters"
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`NativeStartTarget, `NativeStartCore,
    `NativeStartMain, `NativeStartRaw, `AuditNativeStart]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditNativeStart
    if owned.contains moduleName then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration: {n}"
      counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
      total := total + 1
      liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\tprivate={isPrivateName n}\tgenerated={n.isInternalDetail}\t{axs}"
  for name in owned do
    if counts.getD name 0 == 0 then throwError "Empty owned module: {name}"
    liftIO <| IO.println s!"MODULE\t{name}\t{counts.getD name 0}"
  liftIO <| IO.println s!"ALL\t{total}"
  liftIO <| IO.println "ACTUAL_NATIVE_START_EXACT_TARGET_STD3_SAFETY_PASS"
  liftIO <| IO.println "STARTDATA_ONLY_EXITDATA_AND_COMPLETE_CLEARING_SEPARATE"
