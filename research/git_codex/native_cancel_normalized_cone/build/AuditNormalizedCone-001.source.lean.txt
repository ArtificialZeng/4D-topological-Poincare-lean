import NativeCancelNormalizedCone
import Lean
set_option pp.deepTerms true
set_option pp.maxSteps 100000
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`NativeCancelNormalizedCone]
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
  liftIO <| IO.println s!"MODULE\tNativeCancelNormalizedCone\t{count}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

open Poincare4D.NativeRelativeCriticalSwap.CancelNormalizedCone in
#check @normalized_cone_comparison
open Poincare4D.NativeRelativeCriticalSwap.CancelNormalizedCone in
#check @NativeCancelConeConsts
open Poincare4D.NativeRelativeCriticalSwap.CancelNormalizedCone in
#check @NativeCancelConeConsts.hcone
open Poincare4D.NativeRelativeCriticalSwap.CancelNormalizedCone in
#check @exists_nativeCancelConeConsts
#print axioms Poincare4D.NativeRelativeCriticalSwap.CancelNormalizedCone.exists_nativeCancelConeConsts
