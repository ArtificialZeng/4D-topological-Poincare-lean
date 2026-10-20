import ActualNativeGeneralPosition
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeSeparatedTubes,`NativeModelFlowConfinement,`NativeModelFlowExits,`NativeFlowLevelComparison,`NativeNoCommonTrajectories,`ActualNativeGeneralPosition]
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
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.exists_tube_disjoint
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.exists_tube_disjoint


set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.flow_mem_of_negPart_eq_zero
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.flow_mem_of_negPart_eq_zero


set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.flow_mem_of_posPart_eq_zero
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.flow_mem_of_posPart_eq_zero


set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.exists_exit_desc
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.exists_exit_desc


set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.exists_exit_asc
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.exists_exit_asc


set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.flow_level_unique
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.flow_level_unique


set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.flow_eq_of_agree_levels
#print axioms Poincare4D.NativeRelativeCriticalSwap.flow_eq_of_agree_levels


set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.nocommon_of_agree
#print axioms Poincare4D.NativeRelativeCriticalSwap.nocommon_of_agree


set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.exists_native_gradient_generalPosition
#print axioms Poincare4D.NativeRelativeCriticalSwap.exists_native_gradient_generalPosition
