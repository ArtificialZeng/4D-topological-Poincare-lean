import NativeQRegionBottomAssemblyConsumer
import Lean
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeQRegionBottomAssembly.nativeQRegionBottom_of_pball_crossing_large
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeQRegionBottomAssemblyConsumer.exact_raw_qregion_bottom
#print Poincare4D.NativeRelativeCriticalSwap.NativeQRegionBottomAssemblyConsumer.exact_raw_qregion_bottom

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeQRegionBottomAssemblyTarget,
    `NativeQRegionBottomAssembly, `NativeQRegionBottomAssemblyConsumer]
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
  for (supplier, origin) in [
    (`Poincare4D.NativeRelativeCriticalSwap.NativeQRegionFirstFace.nativeQRegionFaceTarget_holds, `NativeQRegionFirstFace),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeBottomQAdapters.nativeSignedQFaceBottom_holds, `NativeBottomQAdapters),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeHiFaceSmallProductMiddle.nativeHiFaceSmallProductMiddle_holds, `NativeHiFaceSmallProductMiddle),
    (`Poincare4D.NativeRelativeCriticalSwap.PFirstAxialEntry.nativePFirstAxialEntryTarget_holds, `NativePFirstAxialEntry)] do
    let some idx := env.getModuleIdxFor? supplier | throwError "Supplier absent {supplier}"
    unless env.header.moduleNames[idx.toNat]! == origin do throwError "Wrong supplier module {supplier}"
    let axs ← collectAxioms supplier
    unless axs.all allowed.contains do throwError "Supplier nonstd3 {supplier}: {axs}"
    liftIO <| IO.println s!"SUPPLIER_ORIGIN_STD3_PASS {supplier}"
  liftIO <| IO.println s!"ALL_OWNED_STD3_SAFETY_PASS COUNT={total}"
  liftIO <| IO.println "EXACT_RAW_THREE_INPUT_QREGION_BOTTOM_PASS"
