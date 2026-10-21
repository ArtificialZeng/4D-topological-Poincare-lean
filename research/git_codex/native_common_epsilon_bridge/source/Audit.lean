import NativeCommonEpsilonBridge
import Lean

set_option pp.maxSteps 100000
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeCommonEpsilonClassification, `NativeCommonEpsilonBridge]
  let moduleNames := env.header.moduleNames
  let constants := env.constants.toList
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in constants do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        if ci.isAxiom then throwError "Owned axiom declaration: {n}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"


#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.nativeArmsAgreeAt
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.nativeArmsAgreeAt

#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.IsClassFun.exists_const_leftSphere_at
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.IsClassFun.exists_const_leftSphere_at

#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.exists_isClassFun_at
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.exists_isClassFun_at

#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.exists_cls_at
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.exists_cls_at

#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.leftSphere_direct_at
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.leftSphere_direct_at

#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.nativeGoodPairAt
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.nativeGoodPairAt

#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.nativeArmsAgreeAt_of_not_goodPairAt
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.nativeArmsAgreeAt_of_not_goodPairAt

#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.exists_bridge_at
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.exists_bridge_at

#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.exists_bridge_at_of_bounded_path
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.exists_bridge_at_of_bounded_path
