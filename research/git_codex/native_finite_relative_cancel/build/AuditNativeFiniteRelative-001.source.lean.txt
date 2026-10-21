import NativeFiniteRelativeConsumer
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeFiniteRelativeCancelTarget, `NativeFiniteRelativeCancel,
    `NativeFiniteRelativeConsumer, `AuditNativeFiniteRelative]
  for n in #[
    `Poincare4D.NativeRelativeCriticalSwap.NativeFiniteRelativeCancel.nativeFiniteRelativeCancelTarget_holds,
    `Poincare4D.NativeRelativeCriticalSwap.NativeFiniteRelativeCancel.exists_relative_assembly,
    `Poincare4D.NativeRelativeCriticalSwap.NativeFiniteRelativeCancel.assemble_eqOn,
    `Poincare4D.NativeRelativeCriticalSwap.NativeFiniteRelativeConsumer.exact_original_raw] do
    unless (env.find? n).isSome do throwError "Missing raw consumer: {n}"
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditNativeFiniteRelative
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing enumerated declaration: {n}"
    let modName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditNativeFiniteRelative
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
    if count==0 && m != `AuditNativeFiniteRelative then
      throwError "No audited declarations: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,m) in #[
    (`Poincare4D.NativeRelativeCriticalSwap.NativeFiniteDisjointCancelTargets.RawCancelPair,
      `NativeFiniteDisjointCancelTarget),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeFiniteDisjointCancelCore.assemble,
      `NativeFiniteDisjointCancelCore),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeFiniteDisjointCancelCore.assemble_conclusion,
      `NativeFiniteDisjointCancelCore),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeRelativeCancelPairStrip.nativeRelativeCancelPairStripTarget_holds,
      `NativeRelativeCancelPairStrip)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original producer: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Original producer replaced: {n}"
  for c in #[
    `Poincare4D.NativeRelativeCriticalSwap.NativeRelativeCancelPairStrip.nativeRelativeCancelPairStripTarget_holds,
    `Poincare4D.NativeRelativeCriticalSwap.NativeFiniteDisjointCancelCore.assemble_conclusion,
    `Poincare4D.NativeRelativeCriticalSwap.NativeFiniteRelativeCancel.assemble_eqOn] do
    let some (.thmInfo info) := env.find?
      `Poincare4D.NativeRelativeCriticalSwap.NativeFiniteRelativeCancel.exists_relative_assembly |
      throwError "Missing actual relative assembler"
    unless info.value.getUsedConstants.contains c do
      throwError "Relative assembler does not use required actual producer: {c}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "FINITE_RELATIVE_CHECKPOINT1_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "FINITE_RELATIVE_CHECKPOINT1_EXPANDED_RAW_CONSUMER_PASS"
