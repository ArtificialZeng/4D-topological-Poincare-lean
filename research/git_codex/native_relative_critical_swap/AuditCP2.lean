import NativeSardTwistedGradient
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeGradientFlowModel,`NativeRelativeGradientFlow,`NativeGradientFlowLaws,`NativeGradientRegularTransport,`NativeRelativeSard,`NativeSardTwistedGradient]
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
#check @Poincare4D.NativeRelativeCriticalSwap.integralCurve_five_of_native
#print axioms Poincare4D.NativeRelativeCriticalSwap.integralCurve_five_of_native

set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.jointFlow_smooth_five_of_native
#print axioms Poincare4D.NativeRelativeCriticalSwap.jointFlow_smooth_five_of_native

set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.exists_original_relative_gradient_flow
#print axioms Poincare4D.NativeRelativeCriticalSwap.exists_original_relative_gradient_flow

set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.toDiffeomorph
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.toDiffeomorph

set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.flow_interior_iff
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.flow_interior_iff

set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.flow_crit
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.flow_crit

set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.relative_flow_eq_of_agree
#print axioms Poincare4D.NativeRelativeCriticalSwap.relative_flow_eq_of_agree

set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.f_flow_eq_sub_of_levels
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.f_flow_eq_sub_of_levels

set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.f_landing
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.f_landing

set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.differentiableOn_sardMap
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.differentiableOn_sardMap

set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.exists_sard_z
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.exists_sard_z

set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.exists_native_sard_twisted_gradient
#print axioms Poincare4D.NativeRelativeCriticalSwap.exists_native_sard_twisted_gradient
