import OriginalNativeRelativeSwap
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeTwoPointRearrangement,`ActualNativePairCutoff,`ActualNativePairSwap,`OriginalNativePairSubstrip,`OriginalNativeRelativeSwap]
  -- Memoize the header projection: its getter maps over ALL module data.
  -- Recomputing it for every declaration made the first gate CPU-bound.
  let moduleNames := env.header.moduleNames
  let constants := env.constants.toList
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in constants do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom: {n}"
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0+1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"


set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.native_two_point_rearrangement_shape
#print axioms Poincare4D.NativeRelativeCriticalSwap.native_two_point_rearrangement_shape


set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.native_rearrangement_compact_interior_support
#print axioms Poincare4D.NativeRelativeCriticalSwap.native_rearrangement_compact_interior_support


set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.original_native_sigmaCompact
#print axioms Poincare4D.NativeRelativeCriticalSwap.original_native_sigmaCompact


set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.exists_native_pair_trajectory_cutoff
#print axioms Poincare4D.NativeRelativeCriticalSwap.exists_native_pair_trajectory_cutoff


set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.exists_native_pair_large_swap
#print axioms Poincare4D.NativeRelativeCriticalSwap.exists_native_pair_large_swap


set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.exists_original_native_pair_substrip
#print axioms Poincare4D.NativeRelativeCriticalSwap.exists_original_native_pair_substrip


set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.exists_original_native_relative_swap
#print axioms Poincare4D.NativeRelativeCriticalSwap.exists_original_native_relative_swap
