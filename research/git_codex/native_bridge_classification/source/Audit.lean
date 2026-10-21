import NativeBridgeClassification
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[ `NativeBridgeArmGeometry, `NativeBridgeClassBase, `NativeBridgeClassExtend, `NativeBridgeClassification ]
  let moduleNames := env.header.moduleNames
  let constants := env.constants.toList
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in constants do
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

set_option pp.piBinderTypes true
#check @Poincare4D.NativeRelativeCriticalSwap.NativeBridgeArmGeometry.armPt
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeBridgeArmGeometry.armPt
#check @Poincare4D.NativeRelativeCriticalSwap.NativeBridgeArmGeometry.armPt_mem_leftModelSphere
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeBridgeArmGeometry.armPt_mem_leftModelSphere
#check @Poincare4D.NativeRelativeCriticalSwap.NativeBridgeArmGeometry.eq_armPt_of_mem_leftModelSphere
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeBridgeArmGeometry.eq_armPt_of_mem_leftModelSphere
#check @Poincare4D.NativeRelativeCriticalSwap.NativeBridgeArmGeometry.isPreconnected_leftModelSphere
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeBridgeArmGeometry.isPreconnected_leftModelSphere
#check @Poincare4D.NativeRelativeCriticalSwap.NativeBridgeArmGeometry.leftModelSphere_nonempty
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeBridgeArmGeometry.leftModelSphere_nonempty
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.critical_le_flow_of_mem_nativeCaptured
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.critical_le_flow_of_mem_nativeCaptured
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.notMem_nativeCaptured_of_f_flow_lt
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.notMem_nativeCaptured_of_f_flow_lt
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.nativeCaptured_index_zero_eq_basin
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.nativeCaptured_index_zero_eq_basin
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.disjoint_bottom_nativeCaptured
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.disjoint_bottom_nativeCaptured
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.disjoint_indexZeroBasin_indexZeroBasin
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.disjoint_indexZeroBasin_indexZeroBasin
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.leftSphere_terminal
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.leftSphere_terminal
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.IsClassFun
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.IsClassFun
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.nativeArmsAgree
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.nativeArmsAgree
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.exists_isClassFun_base
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.exists_isClassFun_base
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.exists_f_flow_lt_of_mem_nativeCaptured
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.exists_f_flow_lt_of_mem_nativeCaptured
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.IsClassFun.extend
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.IsClassFun.extend
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.IsClassFun.exists_const_leftSphere
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.IsClassFun.exists_const_leftSphere
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.exists_isClassFun
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.exists_isClassFun
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.exists_cls
#print axioms Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.exists_cls
