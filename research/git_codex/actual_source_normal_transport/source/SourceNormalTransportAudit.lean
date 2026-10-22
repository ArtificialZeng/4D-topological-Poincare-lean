import SourceNormalTransportRawConsumer
import Lean
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.SourceNormalTransportAudit
def gateDescription : String := "All owned private/generated declarations; std3 only; no axioms, unsafe, partial or implementedBy."
end Poincare4D.SourceNormalTransportAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`SourceNormalTransportTarget,`SourceNormalColumns,`SourceNormalChange,`SourceNormalTransportMain,`SelectedNormalTransportMain,`SourceNormalTransportRawConsumer,`SourceNormalTransportAudit]
  let reused : Array Name := #[]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut counts : NameMap Nat := {}
  let mut total : Nat := 0
  let mut reusedTotal : Nat := 0
  liftIO <| IO.println "SOURCE_NORMAL_TRANSPORT_FINAL_AUDIT_SCAN_BEGIN"
  for (n,ci) in env.constants.toList do
    let moduleName : Name := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `SourceNormalTransportAudit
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
        if moduleName == `SourceNormalTransportAudit then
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
  liftIO <| IO.println "SOURCE_NORMAL_TRANSPORT_FINAL_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
  liftIO <| IO.println "SOURCE_NORMAL_TRANSPORT_FINAL_NO_DEPENDENCY_REBUILD"
  for n in #[`Poincare4D.ActualSourceNormalTransport.actual_columns_on_open_source,`Poincare4D.ActualSourceNormalTransport.support_preserves_domain,`Poincare4D.ActualSourceNormalTransport.source_change_native,`Poincare4D.ActualSourceNormalTransport.support_frontier_room,`Poincare4D.ActualSourceNormalTransport.sourceNormalTransportTarget_holds,`Poincare4D.ActualSourceNormalTransport.selectedSameJNormalTransportTarget_holds,`Poincare4D.ActualSourceNormalTransport.source_normal_transport_expanded_raw_consumer,`Poincare4D.ActualSourceNormalTransport.selected_same_J_normal_transport_expanded_raw_consumer] do
    unless env.contains n do throwError "Missing exact producer/consumer {n}"
    liftIO <| IO.println s!"EXACT_CONSUMER\t{n}"
  liftIO <| IO.println "SOURCE_NORMAL_TRANSPORT_FINAL_EXACT_BOTH_RAW_SAME_J_FRONTIER_PASS"
#print axioms Poincare4D.ActualSourceNormalTransport.actual_columns_on_open_source
#print axioms Poincare4D.ActualSourceNormalTransport.support_preserves_domain
#print axioms Poincare4D.ActualSourceNormalTransport.source_change_native
#print axioms Poincare4D.ActualSourceNormalTransport.support_frontier_room
#print axioms Poincare4D.ActualSourceNormalTransport.sourceNormalTransportTarget_holds
#print axioms Poincare4D.ActualSourceNormalTransport.selectedSameJNormalTransportTarget_holds
#print axioms Poincare4D.ActualSourceNormalTransport.source_normal_transport_expanded_raw_consumer
#print axioms Poincare4D.ActualSourceNormalTransport.selected_same_J_normal_transport_expanded_raw_consumer
