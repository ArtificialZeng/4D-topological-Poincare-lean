import ActualNativeDisjointTwist
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeFlowChartCalculus,`NativeTwistedAscent,`NativeTwistedSpheres,`NativeTwistedSphereDisjoint,`ActualNativeDisjointTwist]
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
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.hasDerivAt_symm_flow_of_pullback
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.hasDerivAt_symm_flow_of_pullback


set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.relative_flow_eq_of_agree_neg
#print axioms Poincare4D.NativeRelativeCriticalSwap.relative_flow_eq_of_agree_neg


set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.hasDerivAt_symm_flow_twisted
#print axioms Poincare4D.NativeRelativeCriticalSwap.hasDerivAt_symm_flow_twisted


set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.twisted_ascent
#print axioms Poincare4D.NativeRelativeCriticalSwap.twisted_ascent


set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.twisted_ascent_end
#print axioms Poincare4D.NativeRelativeCriticalSwap.twisted_ascent_end


set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.leftSphere
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.leftSphere


set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.rightSphere
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.rightSphere


set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.leftSphere_twisted
#print axioms Poincare4D.NativeRelativeCriticalSwap.leftSphere_twisted


set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.rightSphere_twisted_subset
#print axioms Poincare4D.NativeRelativeCriticalSwap.rightSphere_twisted_subset


set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.disjoint_spheres_twisted
#print axioms Poincare4D.NativeRelativeCriticalSwap.disjoint_spheres_twisted


set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.exists_native_disjoint_twisted_gradient
#print axioms Poincare4D.NativeRelativeCriticalSwap.exists_native_disjoint_twisted_gradient
