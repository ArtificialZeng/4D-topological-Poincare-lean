import NativeRestrictedGoodPair
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if env.header.moduleNames[idx.toNat]! == `NativeRestrictedGoodPair then
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unproved or compiler-bypass declaration {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
        count := count+1
        liftIO <| IO.println s!"AUDIT {n} {axs}"
  unless count == 3 do throwError "Expected all3, got {count}"
  liftIO <| IO.println s!"ALL {count} STD3 SAFETY PASS"
#print axioms Poincare4D.NativeRelativeCriticalSwap.RestrictedGoodPair.indexZeroBasin_eq_of_same_flow
#print axioms Poincare4D.NativeRelativeCriticalSwap.RestrictedGoodPair.nativeGoodPairAt_of_same_flow
#check @Poincare4D.NativeRelativeCriticalSwap.RestrictedGoodPair.indexZeroBasin_eq_of_same_flow
#check @Poincare4D.NativeRelativeCriticalSwap.RestrictedGoodPair.nativeGoodPairAt_of_same_flow
