import WholePatchConsumer
import Lean
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.WholePatchAudit
def gateDescription : String := "All owned private/generated declarations; std3 only; no axioms, unsafe, partial or implementedBy."
end Poincare4D.WholePatchAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`HouseholderAlgebra,`WholePatchConsumer,`WholePatchCoordinateConsumer,`WholePatchLoops,`WholePatchMain,`WholePatchPole,`WholePatchQuotient,`WholePatchReading,`WholePatchTarget,`WholePatchTransition,`WholePatchAudit]
  let reused : Array Name := #[]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut counts : NameMap Nat := {}
  let mut total : Nat := 0
  let mut reusedTotal : Nat := 0
  liftIO <| IO.println "WHOLE_PATCH_FINAL_AUDIT_SCAN_BEGIN"
  for (n,ci) in env.constants.toList do
    let moduleName : Name := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `WholePatchAudit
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
        if moduleName == `WholePatchAudit then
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
  liftIO <| IO.println "WHOLE_PATCH_FINAL_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
  liftIO <| IO.println "WHOLE_PATCH_FINAL_NO_DEPENDENCY_REBUILD"
  for n in #[`Poincare4D.ActualWholePatchQuotient.wholePatchAllTauTarget_holds,`Poincare4D.ActualWholePatchQuotient.wholePatchSelectedTarget_holds,`Poincare4D.ActualWholePatchQuotient.whole_patch_raw_all_tau_consumer,`Poincare4D.ActualWholePatchQuotient.whole_patch_raw_selected_consumer,`Poincare4D.ActualWholePatchQuotient.whole_patch_coordinate_checkpoint,`Poincare4D.ActualWholePatchQuotient.globalReading_kernel,`Poincare4D.ActualWholePatchQuotient.globalQuotientEquiv_mk,`Poincare4D.ActualWholePatchQuotient.center_normalization,`Poincare4D.ActualWholePatchQuotient.normalization_complex_mk,`Poincare4D.ActualWholePatchQuotient.global_section_zero,`Poincare4D.ActualWholePatchQuotient.actual_transition,`Poincare4D.ActualWholePatchQuotient.transition_bijective,`Poincare4D.ActualWholePatchQuotient.global_local_loops,`Poincare4D.ActualWholePatchQuotient.contraction_formula] do
    unless env.contains n do throwError "Missing exact producer {n}"
    liftIO <| IO.println s!"EXACT_CONSUMER\t{n}"
  liftIO <| IO.println "WHOLE_PATCH_FINAL_EXACT_WHOLE_ORIGINAL_QUOTIENT_NORMALIZATION_TRANSITION_LOCAL_INDEX_PASS"
#print axioms Poincare4D.ActualWholePatchQuotient.wholePatchAllTauTarget_holds
#print axioms Poincare4D.ActualWholePatchQuotient.wholePatchSelectedTarget_holds
#print axioms Poincare4D.ActualWholePatchQuotient.whole_patch_raw_all_tau_consumer
#print axioms Poincare4D.ActualWholePatchQuotient.whole_patch_raw_selected_consumer
#print axioms Poincare4D.ActualWholePatchQuotient.whole_patch_coordinate_checkpoint
#print axioms Poincare4D.ActualWholePatchQuotient.globalReading_kernel
#print axioms Poincare4D.ActualWholePatchQuotient.globalQuotientEquiv_mk
#print axioms Poincare4D.ActualWholePatchQuotient.center_normalization
#print axioms Poincare4D.ActualWholePatchQuotient.normalization_complex_mk
#print axioms Poincare4D.ActualWholePatchQuotient.global_section_zero
#print axioms Poincare4D.ActualWholePatchQuotient.actual_transition
#print axioms Poincare4D.ActualWholePatchQuotient.transition_bijective
#print axioms Poincare4D.ActualWholePatchQuotient.global_local_loops
#print axioms Poincare4D.ActualWholePatchQuotient.contraction_formula
