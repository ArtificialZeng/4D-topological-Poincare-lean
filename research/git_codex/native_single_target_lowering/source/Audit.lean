import NativeSingleTargetLowering
import Lean

/-! One strict all-owned gate for substantive checkpoint 1. Includes private
and generated declarations and rejects nonstandard dependencies, owned axioms,
unsafe, partial and implementedBy declarations. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeSingleTargetLowering]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom declaration: {n}"
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

open Poincare4D.NativeRelativeCriticalSwap.SingleTargetLowering in
section
#check @native_single_target_rearrangement_shape
#check @exists_native_single_target_lowering_of_cutoff
#check @exists_native_single_target_lowering_of_radius_cutoff
#check @single_target_no_common_of_allPairs
end

#print axioms Poincare4D.NativeRelativeCriticalSwap.SingleTargetLowering.native_single_target_rearrangement_shape
#print axioms Poincare4D.NativeRelativeCriticalSwap.SingleTargetLowering.exists_native_single_target_lowering_of_cutoff
#print axioms Poincare4D.NativeRelativeCriticalSwap.SingleTargetLowering.exists_native_single_target_lowering_of_radius_cutoff
#print axioms Poincare4D.NativeRelativeCriticalSwap.SingleTargetLowering.single_target_no_common_of_allPairs
