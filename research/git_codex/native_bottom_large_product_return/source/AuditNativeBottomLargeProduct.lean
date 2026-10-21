import NativeBottomLargeProductReturn
import Lean

#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeBottomLargeProductReturn.nativeHiFaceLargeProductReturn_of_hit_cover
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeBottomLargeProductReturn.nativeHiFaceLargeProductReturn_holds
#check @Poincare4D.NativeRelativeCriticalSwap.NativeBottomLargeProductReturn.nativeHiFaceLargeProductReturn_holds
open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let origins : Array (Name × Name) := #[
    (`Poincare4D.NativeRelativeCriticalSwap.NativeReachBottomLeaves.nativeHiFaceLargeProductReturn,`NativeReachBottomLeaves),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeQRegionGeometryTargets.qRegion,`NativeQRegionGeometryTarget),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveFaceTargets.qNormProductSq,`NativeQPositiveFaceTarget),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveFaceTargets.qNormProductBound,`NativeQPositiveFaceTarget),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeCancelModificationTargets.nativeReachBottomTarget,`NativeCancelModificationTarget),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeCancelModificationTargets.nativeReachTopTarget,`NativeCancelModificationTarget),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeCancelModificationTargets.nativeCancelModificationTarget,`NativeCancelModificationTarget),
    (`DifferentialGeometry.Topology.ModifiedWithin,`DifferentialGeometry.Topology.Morse.Strip.Defs),
    (`DifferentialGeometry.Topology.MorseStrip,`DifferentialGeometry.Topology.Morse.Strip.Defs),
    (`Poincare4D.NativeRelativeCriticalSwap.GoodCancelConsts.parameters,`NativeGoodCancelConstsTarget),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeCancelFieldAssembly.Parameters.field,`NativeCancelFieldAssembly)]
  for (n,expected) in origins do
    let some idx := env.getModuleIdxFor? n | throwError "Missing frozen declaration {n}"
    unless env.header.moduleNames[idx.toNat]! == expected do
      throwError "Changed provenance for {n}"
  liftIO <| IO.println "FROZEN_RAW_TARGET_AND_ORIGINAL_DEFINITION_ORIGINS_PASS"
  let owned : Array Name := #[`NativeBottomLargeProductTarget,`NativeBottomLargeProductGeometry,`NativeBottomLargeProductReturn]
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
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
        counts := counts.insert mn (counts.getD mn 0+1)
        total := total+1
  for mn in owned do
    unless counts.getD mn 0>0 do throwError "Empty owned module {mn}"
    liftIO <| IO.println s!"MODULE\t{mn}\t{counts.getD mn 0}"
  let exactName := `Poincare4D.NativeRelativeCriticalSwap.NativeBottomLargeProductReturn.nativeHiFaceLargeProductReturn_holds
  let axs ←collectAxioms exactName
  unless axs.all allowed.contains do throwError "Invalid raw consumer axioms {axs}"
  liftIO <| IO.println s!"AUDIT_MODULE_STD3_SAFETY_PASS COUNT={total}"
  liftIO <| IO.println "EXACT_FROZEN_RAW_LARGE_PRODUCT_CONSUMER_PASS"
