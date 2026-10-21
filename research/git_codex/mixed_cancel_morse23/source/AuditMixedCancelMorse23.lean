import MixedMorse23Consumer
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`MixedCancelTarget, `MixedCancelLocal,
    `MixedWindowEncoding, `MixedCancelAssembly, `MixedMorse23Final,
    `MixedMorse23Consumer, `AuditMixedCancelMorse23]
  for n in #[
    `Poincare4D.NativeRelativeCriticalSwap.MixedCancelLocal.mixedLocalTarget_holds,
    `Poincare4D.NativeRelativeCriticalSwap.MixedCancelAssembly.mixedPreservationTarget_holds,
    `Poincare4D.NativeRelativeCriticalSwap.MixedMorse23Final.mixedMorse23Target_holds,
    `Poincare4D.NativeRelativeCriticalSwap.MixedMorse23Final.actual_empty_family,
    `Poincare4D.NativeRelativeCriticalSwap.MixedMorse23Consumer.exact_raw_preservation,
    `Poincare4D.NativeRelativeCriticalSwap.MixedMorse23Consumer.exact_raw_conditional_morse23,
    `Poincare4D.NativeRelativeCriticalSwap.MixedMorse23Consumer.expanded_original_mixed_consumer,
    `Poincare4D.NativeRelativeCriticalSwap.MixedMorse23Consumer.actual_countable_morse_inputs] do
    unless (env.find? n).isSome do throwError "Missing exact conditional/empty consumer: {n}"
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditMixedCancelMorse23
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing enumerated declaration: {n}"
    let modName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditMixedCancelMorse23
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
    if count==0 && m != `AuditMixedCancelMorse23 then throwError "No audited declarations: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,m) in #[
    (`Poincare4D.CountableMorseSupplier.OriginalMorseData, `ActualMorseInputs),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeFiniteDisjointCancelTargets.RawCancelPair,
      `NativeFiniteDisjointCancelTarget),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeOpenEndPair.nativeOpenEndPairTarget_holds,
      `NativeOpenEndPair),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeHighPairCancel.nativeHighPairCancelTarget_holds,
      `NativeHighPairCancel),
    (`Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse.originalMorseData_of_ambient_open,
      `CancelOriginalOpenEndsCore),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeLocallyFiniteCancelCore.assemble,
      `NativeLocallyFiniteCancelCore),
    (`Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse.compact_sublevels_of_window_control,
      `CancelOriginalSublevels)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original API: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Original API replaced: {n}"
  for (n,c) in #[
    (`Poincare4D.NativeRelativeCriticalSwap.MixedCancelLocal.original_low_strip,
      `Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse.original_endpoint_regular),
    (`Poincare4D.NativeRelativeCriticalSwap.MixedCancelLocal.mixedLocalTarget_holds,
      `Poincare4D.NativeRelativeCriticalSwap.NativeOpenEndPair.nativeOpenEndPairTarget_holds),
    (`Poincare4D.NativeRelativeCriticalSwap.MixedCancelLocal.mixedLocalTarget_holds,
      `Poincare4D.NativeRelativeCriticalSwap.NativeHighPairCancel.nativeHighPairCancelTarget_holds),
    (`Poincare4D.NativeRelativeCriticalSwap.MixedCancelAssembly.preservation_of_local_windows,
      `Poincare4D.NativeRelativeCriticalSwap.NativeLocallyFiniteCancelCore.assemble_smooth),
    (`Poincare4D.NativeRelativeCriticalSwap.MixedCancelAssembly.preservation_of_local_windows,
      `Poincare4D.NativeRelativeCriticalSwap.NativeLocallyFiniteCancelCore.assemble_preimages),
    (`Poincare4D.NativeRelativeCriticalSwap.MixedCancelAssembly.preservation_of_local_windows,
      `Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse.compact_sublevels_of_window_control),
    (`Poincare4D.NativeRelativeCriticalSwap.MixedCancelAssembly.preservation_of_local_windows,
      `Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse.assembled_open_fixed),
    (`Poincare4D.NativeRelativeCriticalSwap.MixedCancelAssembly.preservation_of_local_windows,
      `Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse.originalMorseData_of_ambient_open),
    (`Poincare4D.NativeRelativeCriticalSwap.MixedCancelAssembly.mixedPreservationTarget_holds,
      `Poincare4D.NativeRelativeCriticalSwap.MixedCancelLocal.mixedLocalTarget_holds),
    (`Poincare4D.NativeRelativeCriticalSwap.MixedMorse23Final.mixedMorse23Target_holds,
      `Poincare4D.NativeRelativeCriticalSwap.MixedCancelAssembly.mixedPreservationTarget_holds),
    (`Poincare4D.NativeRelativeCriticalSwap.MixedMorse23Final.actual_empty_family,
      `Poincare4D.NativeRelativeCriticalSwap.MixedMorse23Final.mixedMorse23Target_holds),
    (`Poincare4D.NativeRelativeCriticalSwap.MixedMorse23Consumer.actual_countable_morse_inputs,
      `Poincare4D.CountableMorseSupplier.exists_actual_morse_inputs)] do
    let some (.thmInfo info) := env.find? n | throwError "Missing actual theorem: {n}"
    unless info.value.getUsedConstants.contains c do
      throwError "Proof omits required actual producer: {n}, {c}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "MIXED_CANCEL_MORSE23_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "MIXED_CANCEL_MORSE23_CONDITIONAL_RAW_EXPANDED_EMPTY_AND_MORSEINPUTS_PASS"
