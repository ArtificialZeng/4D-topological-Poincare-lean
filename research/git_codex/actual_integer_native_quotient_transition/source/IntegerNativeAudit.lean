import IntegerNativeRawConsumer
import Lean
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.IntegerNativeAudit
def gateDescription : String := "All owned private/generated declarations; std3 only; no axioms, unsafe, partial or implementedBy."
end Poincare4D.IntegerNativeAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`IntegerModelCore,`IntegerNativeAudit,`IntegerNativeContinuity,`IntegerNativeKernel,`IntegerNativeMain,`IntegerNativeRawConsumer,`IntegerNativeTarget,`IntegerPointwiseTransition]
  let reused : Array Name := #[]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut counts : NameMap Nat := {}
  let mut total : Nat := 0
  let mut reusedTotal : Nat := 0
  liftIO <| IO.println "INTEGER_NATIVE_FINAL_AUDIT_SCAN_BEGIN"
  for (n,ci) in env.constants.toList do
    let moduleName : Name := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `IntegerNativeAudit
    if owned.contains moduleName || reused.contains moduleName then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard dependency {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden declaration {n}"
      counts := counts.insert moduleName ((counts.find? moduleName).getD 0+1)
      if reused.contains moduleName then
        reusedTotal := reusedTotal+1
        liftIO <| IO.println s!"REUSE\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
      else
        total := total+1
        if moduleName == `IntegerNativeAudit then
          liftIO <| IO.println s!"AUDIT_CURRENT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
        else
          liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let count := (counts.find? moduleName).getD 0
    if count == 0 then throwError "Empty owned module {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{count}"
  for moduleName in reused do
    let count := (counts.find? moduleName).getD 0
    if count == 0 then throwError "Empty reused module {moduleName}"
    liftIO <| IO.println s!"REUSED_MODULE\t{moduleName}\t{count}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println s!"REUSED_COUNT\t{reusedTotal}"
  liftIO <| IO.println "INTEGER_NATIVE_FINAL_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
  liftIO <| IO.println "INTEGER_NATIVE_FINAL_NO_DEPENDENCY_REBUILD"
  for n in #[`Poincare4D.ActualIntegerNativeQuotientTransition.integerNativeQuotientTransitionTarget_holds,`Poincare4D.ActualIntegerNativeQuotientTransition.integer_native_expanded_raw_consumer,`Poincare4D.ActualIntegerNativeQuotientTransition.model_right_inverse,`Poincare4D.ActualIntegerNativeQuotientTransition.model_kernel,`Poincare4D.ActualIntegerNativeQuotientTransition.modelLift_continuous,`Poincare4D.ActualIntegerNativeQuotientTransition.nativePush_bijective,`Poincare4D.ActualIntegerNativeQuotientTransition.actual_derivative_factor,`Poincare4D.ActualIntegerNativeQuotientTransition.actual_range,`Poincare4D.ActualIntegerNativeQuotientTransition.nativeLinear_value,`Poincare4D.ActualIntegerNativeQuotientTransition.nativeLinear_surjective,`Poincare4D.ActualIntegerNativeQuotientTransition.nativeLinear_kernel,`Poincare4D.ActualIntegerNativeQuotientTransition.reading_factor,`Poincare4D.ActualIntegerNativeQuotientTransition.transitionMap_bijective,`Poincare4D.ActualIntegerNativeQuotientTransition.actualTransition_value,`Poincare4D.ActualIntegerNativeQuotientTransition.nativeValue_continuous,`Poincare4D.ActualIntegerNativeQuotientTransition.actualTransition_continuous,`Poincare4D.ActualIntegerNativeQuotientTransition.actualTransition_det_ne_zero] do
    unless env.contains n do throwError "Missing actual producer/consumer {n}"
    liftIO <| IO.println s!"EXACT_CONSUMER\t{n}"
  liftIO <| IO.println "INTEGER_NATIVE_FINAL_EXACT_RAW_TARGET_ARBITRARY_TRIVIALIZATION_PASS"
#print axioms Poincare4D.ActualIntegerNativeQuotientTransition.integerNativeQuotientTransitionTarget_holds
#print axioms Poincare4D.ActualIntegerNativeQuotientTransition.integer_native_expanded_raw_consumer
#print axioms Poincare4D.ActualIntegerNativeQuotientTransition.actualTransition_det_ne_zero
