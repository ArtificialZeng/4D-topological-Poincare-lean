import NativeCancelPairStripConsumers
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeCancelPairStripTarget, `NativeCancelPairStripCore,
    `NativeCancelPairSubstrip, `NativeCancelPairStripFromBottom,
    `NativeCancelPairStripConsumers, `AuditNativeCancelPairStrip]
  for n in #[
    `Poincare4D.NativeRelativeCriticalSwap.NativeCancelPairStripTargets.nativeCancelPairStripTarget,
    `Poincare4D.NativeRelativeCriticalSwap.NativeCancelPairStripCore.nativeCancelPairStripTarget_of_modification,
    `Poincare4D.NativeRelativeCriticalSwap.NativeCancelPairSubstrip.exists_cancel_pair_substrip,
    `Poincare4D.NativeRelativeCriticalSwap.NativeCancelPairStripFromBottom.nativeCancelPairStripTarget_of_bottom,
    `Poincare4D.NativeRelativeCriticalSwap.NativeCancelPairStripConsumers.exact_raw_from_modification,
    `Poincare4D.NativeRelativeCriticalSwap.NativeCancelPairStripConsumers.exact_raw_from_bottom] do
    unless (env.find? n).isSome do throwError "Missing exact consumer: {n}"
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditNativeCancelPairStrip
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing enumerated declaration: {n}"
    let modName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditNativeCancelPairStrip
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
    if count==0 && m != `AuditNativeCancelPairStrip then
      throwError "No audited declarations: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,m) in #[
    (`Poincare4D.NativeRelativeCriticalSwap.NativeCancelPairStripTargets.nativeCancelPairStripTarget,
      `NativeCancelPairStripTarget),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeCancelModificationTargets.nativeCancelModificationTarget,
      `NativeCancelModificationTarget),
    (`Poincare4D.NativeRelativeCriticalSwap.CancelBufferCone.exists_canonical_buffer_cone,
      `NativeCancelBufferCone),
    (`Poincare4D.NativeRelativeCriticalSwap.GoodCancelConsts.nativeGoodCancelConstsTarget_holds,
      `NativeGoodCancelConsts),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeCancelFlowLaws.exists_canonical_field_flow,
      `NativeCancelFlowLaws),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeCancelFromBottom.nativeCancelModificationTarget_of_bottom,
      `NativeCancelFromBottom)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original producer: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Original producer replaced: {n}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "LEAD013_PAIR_STRIP_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "LEAD013_PAIR_STRIP_EXACT_RAW_CONDITIONAL_CONSUMERS_PASS"
