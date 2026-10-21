import NativeCancelPairStripFinalConsumer
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeCancelPairStripFinal, `NativeCancelPairStripFinalConsumer,
    `AuditNativeCancelPairStripFinal]
  for n in #[
    `Poincare4D.NativeRelativeCriticalSwap.NativeCancelPairStripFinal.nativeCancelPairStripTarget_holds,
    `Poincare4D.NativeRelativeCriticalSwap.NativeCancelPairStripFinalConsumer.exact_original_raw] do
    unless (env.find? n).isSome do throwError "Missing exact consumer: {n}"
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditNativeCancelPairStripFinal
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing enumerated declaration: {n}"
    let modName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditNativeCancelPairStripFinal
    if owned.contains modName then
      if ci.isAxiom then throwError "Owned axiom: {n}"
      if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unsafe/partial/implementedBy: {n}"
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
      liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
      counts := counts.insert modName (counts.getD modName 0+1)
      total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && m != `AuditNativeCancelPairStripFinal then
      throwError "No audited declarations: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,m) in #[
    (`Poincare4D.NativeRelativeCriticalSwap.NativeCancelPairStripTargets.nativeCancelPairStripTarget,
      `NativeCancelPairStripTarget),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeBottomFinal.nativeCancelModificationTarget_holds,
      `NativeBottomFinal)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original producer: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Original producer replaced: {n}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "STRIP_FINAL_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "STRIP_FINAL_EXACT_RAW_UNCONDITIONAL_CONSUMER_PASS"
