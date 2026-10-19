import LiteralNativeEndPair
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`ActualCutModelPair, `ActualJointEndPairs, `NativePhysicalEndCharts,
    `NativeEndPairTransport, `NativePairValue, `OriginalNativeCells, `LiteralNativeEndPair]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do
          throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe declaration: {n}"
        if ci.isAxiom then
          throwError "Unexpected axiomatic declaration: {n}"
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs}"
  if count == 0 then throwError "Empty declaration audit"
  liftIO <| IO.println s!"COUNT\t{count}"

#print axioms Poincare4D.ActualBoundedEndPair.bottomPhysicalHomeomorph
#print axioms Poincare4D.ActualBoundedEndPair.topPhysicalHomeomorph
#print axioms Poincare4D.ActualBoundedEndPair.nativeBottomLiteralPairHomeomorph
#print axioms Poincare4D.ActualBoundedEndPair.nativeTopLiteralPairHomeomorph
#print axioms Poincare4D.ActualBoundedEndPair.nativeBottomPair_end_iff
#print axioms Poincare4D.ActualBoundedEndPair.nativeTopPair_deep_fixed
