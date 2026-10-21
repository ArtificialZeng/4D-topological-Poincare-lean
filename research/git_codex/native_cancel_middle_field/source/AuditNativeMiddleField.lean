import NativeMiddleField
import Lean
set_option pp.deepTerms true
set_option pp.maxSteps 100000
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`NativeMiddleField]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let mod := env.header.moduleNames[idx.toNat]!
      if owned.contains mod then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Forbidden owned declaration: {n}"
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{mod}\t{n}\t{axs}"
  if count == 0 then throwError "Empty coverage"
  liftIO <| IO.println s!"MODULE\tNativeMiddleField\t{count}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

#print Poincare4D.NativeRelativeCriticalSwap.NativeMiddleField.Parameters
#check @Poincare4D.NativeRelativeCriticalSwap.NativeMiddleField.Parameters.contMDiff_localizedMiddle
#check @Poincare4D.NativeRelativeCriticalSwap.NativeMiddleField.Parameters.isCompact_tsupport_localizedMiddle
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeMiddleField.Parameters.contMDiff_localizedMiddle
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeMiddleField.Parameters.isCompact_tsupport_localizedMiddle
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeMiddleField.Parameters.localizedMiddle_eq_zero_on_ends
