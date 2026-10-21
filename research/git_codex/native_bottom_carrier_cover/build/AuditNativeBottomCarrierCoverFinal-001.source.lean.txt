import NativeBottomCarrierCoverFinal
import NativeBottomCarrierCoverConsumer
import Lean
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeBottomCarrierCoverFinal.nativeCarrierCover_holds
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeBottomCarrierCoverFinal.exact_raw_unconditional_carrier_cover
#print Poincare4D.NativeRelativeCriticalSwap.NativeBottomCarrierCoverFinal.exact_raw_unconditional_carrier_cover

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeBottomCarrierCoverTarget,
    `NativeBottomCarrierCoverCore, `NativeBottomCarrierCoverConsumer, `NativeBottomCarrierCoverFinal]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let mn := env.header.moduleNames[idx.toNat]!
      if owned.contains mn then
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Owned axiom/unsafe/partial/implementedBy: {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstd3 for {n}: {axs}"
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
        counts := counts.insert mn (counts.getD mn 0+1)
        total := total+1
  for mn in owned do
    unless counts.getD mn 0>0 do throwError "Empty owned module {mn}"
    liftIO <| IO.println s!"MODULE\t{mn}\t{counts.getD mn 0}"
  let supplier := `Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomCore.nativeSupportCasesTarget_of_tubeHigh
  let some idx := env.getModuleIdxFor? supplier | throwError "Supplier absent"
  unless env.header.moduleNames[idx.toNat]! == `NativeQSideSupport do
    throwError "Supplier is not the existing NativeQSideSupport declaration"
  let axs ← collectAxioms supplier
  unless axs.all allowed.contains do throwError "Supplier nonstd3: {axs}"
  liftIO <| IO.println s!"SUPPLIER_ORIGIN_STD3_PASS {supplier}"
  let recovery := `Poincare4D.NativeRelativeCriticalSwap.NativeTubeHighQPositiveRecovery.nativeTubeHighQPositiveTarget_holds
  let some recoveryIdx := env.getModuleIdxFor? recovery | throwError "Recovery supplier absent"
  unless env.header.moduleNames[recoveryIdx.toNat]! == `NativeTubeHighQPositiveRecovery do
    throwError "Wrong recovery supplier module"
  let recoveryAxioms ← collectAxioms recovery
  unless recoveryAxioms.all allowed.contains do throwError "Recovery nonstd3 {recoveryAxioms}"
  liftIO <| IO.println s!"SUPPLIER_ORIGIN_STD3_PASS {recovery}"
  liftIO <| IO.println s!"ALL_OWNED_STD3_SAFETY_PASS COUNT={total}"
  liftIO <| IO.println "EXACT_RAW_UNCONDITIONAL_CARRIER_COVER_PASS"
