import NativeBottomExpandedConsumers
import Lean

#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeBottomExpandedConsumers.expanded_native_reach_bottom
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeBottomExpandedConsumers.expanded_native_reach_top
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeBottomExpandedConsumers.expanded_native_cancel_modification
#check @Poincare4D.NativeRelativeCriticalSwap.NativeBottomExpandedConsumers.expanded_native_reach_bottom
#check @Poincare4D.NativeRelativeCriticalSwap.NativeBottomExpandedConsumers.expanded_native_reach_top
#check @Poincare4D.NativeRelativeCriticalSwap.NativeBottomExpandedConsumers.expanded_native_cancel_modification

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let origins : Array (Name × Name) := #[
    (`Poincare4D.NativeRelativeCriticalSwap.NativeCancelModificationTargets.nativeReachBottomTarget,`NativeCancelModificationTarget),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeCancelModificationTargets.nativeReachTopTarget,`NativeCancelModificationTarget),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeCancelModificationTargets.nativeCancelModificationTarget,`NativeCancelModificationTarget),
    (`DifferentialGeometry.Topology.ModifiedWithin,`DifferentialGeometry.Topology.Morse.Strip.Defs),
    (`DifferentialGeometry.Topology.MorseStrip,`DifferentialGeometry.Topology.Morse.Strip.Defs),
    (`Poincare4D.NativeRelativeCriticalSwap.GoodCancelConsts.parameters,`NativeGoodCancelConstsTarget),
    (`Poincare4D.NativeRelativeCriticalSwap.GoodCancelConsts.NativeGood,`NativeGoodCancelConstsTarget),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeCancelFieldAssembly.Parameters.field,`NativeCancelFieldAssembly),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeCancelFieldAssembly.Parameters.carrier,`NativeCancelFieldAssembly),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeBottomFinal.nativeReachBottomTarget_holds,`NativeBottomFinal),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeBottomFinal.nativeReachTopTarget_holds,`NativeBottomFinal),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeBottomFinal.nativeCancelModificationTarget_holds,`NativeBottomFinal)]
  for (n,expected) in origins do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration {n}"
    unless env.header.moduleNames[idx.toNat]! == expected do
      throwError "Changed provenance for {n}"
    liftIO <| IO.println s!"ORIGIN\t{n}\t{expected}"
  let owned : Array Name := #[`NativeBottomQAdapters,`NativeBottomCrossingAdapters,`NativeBottomFinal,`NativeBottomExpandedConsumers]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let mn := env.header.moduleNames[idx.toNat]!
      if owned.contains mn then
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Owned axiom/unsafe/partial/implementedBy: {n}"
        let axs ←collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstd3 for {n}: {axs}"
        liftIO <| IO.println s!"AUDIT\t{n}\t{mn}\tprivate={isPrivateName n}\tgenerated={n.isInternalDetail}\t{axs}"
        counts := counts.insert mn (counts.getD mn 0+1)
        total := total+1
  for mn in owned do
    unless counts.getD mn 0>0 do throwError "No current owned declaration {mn}"
    liftIO <| IO.println s!"MODULE\t{mn}\t{counts.getD mn 0}"
  liftIO <| IO.println s!"ALL_OWNED_STD3_SAFETY_PASS COUNT={total}"
  liftIO <| IO.println "EXACT_EXPANDED_RAW_BOTTOM_TOP_MODIFICATION_CONSUMERS_PASS"
