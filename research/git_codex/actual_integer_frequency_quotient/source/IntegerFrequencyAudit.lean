import IntegerFrequencyRawConsumer
import Lean
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.IntegerFrequencyAudit
def gateDescription : String := "All owned private/generated declarations; std3 only; no axioms, unsafe, partial or implementedBy."
end Poincare4D.IntegerFrequencyAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`FrequencyBottomReading,`FrequencyColumns,`FrequencyHouseholder,`IntegerFrequencyAudit,`IntegerFrequencyBoundaryMain,`IntegerFrequencyQuotientMain,`IntegerFrequencyQuotientTarget,`IntegerFrequencyRawConsumer]
  let reused : Array Name := #[]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut counts : NameMap Nat := {}
  let mut total : Nat := 0
  let mut reusedTotal : Nat := 0
  liftIO <| IO.println "INTEGER_FREQUENCY_FINAL_AUDIT_SCAN_BEGIN"
  for (n,ci) in env.constants.toList do
    let moduleName : Name := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `IntegerFrequencyAudit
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
        if moduleName == `IntegerFrequencyAudit then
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
  liftIO <| IO.println "INTEGER_FREQUENCY_FINAL_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
  liftIO <| IO.println "INTEGER_FREQUENCY_FINAL_NO_DEPENDENCY_REBUILD"
  for n in #[`Poincare4D.ActualIntegerFrequencyQuotient.integerFrequencyQuotientTarget_holds,`Poincare4D.ActualIntegerFrequencyQuotient.integerFrequencyBoundaryTarget_holds,`Poincare4D.ActualIntegerFrequencyQuotient.integerFrequencyFullQuotientTarget_holds,`Poincare4D.ActualIntegerFrequencyQuotient.integer_frequency_expanded_raw_consumer,`Poincare4D.ActualIntegerFrequencyQuotient.multiReading_kernel,`Poincare4D.ActualIntegerFrequencyQuotient.multi_right_inverse,`Poincare4D.ActualIntegerFrequencyQuotient.multiQuotientEquiv_mk,`Poincare4D.ActualIntegerFrequencyQuotient.multiReading_continuous,`Poincare4D.ActualIntegerFrequencyQuotient.multiRightInverse_continuous,`Poincare4D.ActualIntegerFrequencyQuotient.pole_clearance,`Poincare4D.ActualIntegerFrequencyQuotient.bottom_reading_formula,`Poincare4D.ActualIntegerFrequencyQuotient.bottom_denominator_pos,`Poincare4D.ActualIntegerFrequencyQuotient.bottom_e1_not_range,`Poincare4D.ActualIntegerFrequencyQuotient.bottom_reading_nonzero,`Poincare4D.ActualIntegerFrequencyQuotient.left_edge_reading,`Poincare4D.ActualIntegerFrequencyQuotient.right_edge_reading,`Poincare4D.ActualIntegerFrequencyQuotient.top_edge_reading,`Poincare4D.ActualIntegerFrequencyQuotient.all_frontier_nonzero] do
    unless env.contains n do throwError "Missing actual producer/consumer {n}"
    liftIO <| IO.println s!"EXACT_CONSUMER\t{n}"
  liftIO <| IO.println "INTEGER_FREQUENCY_FINAL_EXACT_FULL_CP1_CP2_RAW_CONSUMER_PASS"
#print axioms Poincare4D.ActualIntegerFrequencyQuotient.integerFrequencyQuotientTarget_holds
#print axioms Poincare4D.ActualIntegerFrequencyQuotient.integerFrequencyBoundaryTarget_holds
#print axioms Poincare4D.ActualIntegerFrequencyQuotient.integerFrequencyFullQuotientTarget_holds
#print axioms Poincare4D.ActualIntegerFrequencyQuotient.integer_frequency_expanded_raw_consumer
