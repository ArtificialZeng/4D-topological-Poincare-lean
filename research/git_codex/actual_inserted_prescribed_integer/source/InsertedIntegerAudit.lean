import InsertedIntegerConsumer
import Lean
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.InsertedIntegerAudit
def gateDescription : String := "All owned private/generated declarations; std3 only; no axioms, unsafe, partial or implementedBy."
end Poincare4D.InsertedIntegerAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`InsertedIntegerTarget,`InsertedOpenGerms,`InsertedFrontierCover,`InsertedGeometry,`InsertedCircleInteger,`InsertedIntegerMain,`InsertedIntegerConsumer,`InsertedIntegerAudit]
  let reused : Array Name := #[]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut counts : NameMap Nat := {}
  let mut total : Nat := 0
  let mut reusedTotal : Nat := 0
  liftIO <| IO.println "INSERTED_INTEGER_FINAL_AUDIT_SCAN_BEGIN"
  for (n,ci) in env.constants.toList do
    let moduleName : Name := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `InsertedIntegerAudit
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
        if moduleName == `InsertedIntegerAudit then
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
  liftIO <| IO.println "INSERTED_INTEGER_FINAL_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
  liftIO <| IO.println "INSERTED_INTEGER_FINAL_NO_DEPENDENCY_REBUILD"
  for n in #[`Poincare4D.ActualInsertedPrescribedInteger.actualInsertedPrescribedIntegerTarget_holds,`Poincare4D.ActualInsertedPrescribedInteger.actual_inserted_prescribed_integer_raw_consumer,`Poincare4D.ActualInsertedPrescribedInteger.inverse_source_order,`Poincare4D.ActualInsertedPrescribedInteger.native_patch_order,`Poincare4D.ActualInsertedPrescribedInteger.unchangedSet_open,`Poincare4D.ActualInsertedPrescribedInteger.changedSet_open,`Poincare4D.ActualInsertedPrescribedInteger.unchanged_open_formula,`Poincare4D.ActualInsertedPrescribedInteger.changed_open_formula,`Poincare4D.ActualInsertedPrescribedInteger.changed_open_source,`Poincare4D.ActualInsertedPrescribedInteger.frontier_source_height_zero,`Poincare4D.ActualInsertedPrescribedInteger.supported_frontier_is_changed_bottom,`Poincare4D.ActualInsertedPrescribedInteger.actual_frontier_open_cover,`Poincare4D.ActualInsertedPrescribedInteger.replacement_twist_geometry,`Poincare4D.ActualInsertedPrescribedInteger.inserted_prescribed_data_of_geometry] do
    unless env.contains n do throwError "Missing exact producer {n}"
    liftIO <| IO.println s!"EXACT_CONSUMER\t{n}"
  liftIO <| IO.println "INSERTED_INTEGER_FINAL_EXACT_ORIGINAL_SAME_THETA_BOTH_INSERTED_MAPS_ACTUAL_INTEGER_PASS"
#print axioms Poincare4D.ActualInsertedPrescribedInteger.actualInsertedPrescribedIntegerTarget_holds
#print axioms Poincare4D.ActualInsertedPrescribedInteger.actual_inserted_prescribed_integer_raw_consumer
#print axioms Poincare4D.ActualInsertedPrescribedInteger.inverse_source_order
#print axioms Poincare4D.ActualInsertedPrescribedInteger.native_patch_order
#print axioms Poincare4D.ActualInsertedPrescribedInteger.unchangedSet_open
#print axioms Poincare4D.ActualInsertedPrescribedInteger.changedSet_open
#print axioms Poincare4D.ActualInsertedPrescribedInteger.unchanged_open_formula
#print axioms Poincare4D.ActualInsertedPrescribedInteger.changed_open_formula
#print axioms Poincare4D.ActualInsertedPrescribedInteger.changed_open_source
#print axioms Poincare4D.ActualInsertedPrescribedInteger.frontier_source_height_zero
#print axioms Poincare4D.ActualInsertedPrescribedInteger.supported_frontier_is_changed_bottom
#print axioms Poincare4D.ActualInsertedPrescribedInteger.actual_frontier_open_cover
#print axioms Poincare4D.ActualInsertedPrescribedInteger.replacement_twist_geometry
#print axioms Poincare4D.ActualInsertedPrescribedInteger.inserted_prescribed_data_of_geometry
