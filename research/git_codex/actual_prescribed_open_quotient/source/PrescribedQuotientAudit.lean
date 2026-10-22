import PrescribedQuotientConsumer
import PrescribedQuotientRawConsumer
import Lean
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.PrescribedQuotientAudit
def gateDescription : String := "All owned private/generated declarations; std3 only; no axioms, unsafe, partial or implementedBy."
end Poincare4D.PrescribedQuotientAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`PrescribedQuotientTarget,`PrescribedQuotientRoom,`PrescribedQuotientKernel,`PrescribedQuotientRealization,`PrescribedQuotientMain,`PrescribedQuotientRawConsumer,`PrescribedQuotientConsumer,`PrescribedQuotientAudit]
  let reused : Array Name := #[]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut counts : NameMap Nat := {}
  let mut total : Nat := 0
  let mut reusedTotal : Nat := 0
  liftIO <| IO.println "PRESCRIBED_OPEN_QUOTIENT_FINAL_AUDIT_SCAN_BEGIN"
  for (n,ci) in env.constants.toList do
    let moduleName : Name := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `PrescribedQuotientAudit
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
        if moduleName == `PrescribedQuotientAudit then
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
  liftIO <| IO.println "PRESCRIBED_OPEN_QUOTIENT_FINAL_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
  liftIO <| IO.println "PRESCRIBED_OPEN_QUOTIENT_FINAL_NO_DEPENDENCY_REBUILD"
  for n in #[`Poincare4D.ActualPrescribedOpenQuotient.native_zero_local_diffeomorph,`Poincare4D.ActualPrescribedOpenQuotient.product_local_diffeomorph_room,`Poincare4D.ActualPrescribedOpenQuotient.step_source_interior,`Poincare4D.ActualPrescribedOpenQuotient.nonlinear_kernel,`Poincare4D.ActualPrescribedOpenQuotient.nonlinear_eq_or_interior,`Poincare4D.ActualPrescribedOpenQuotient.frontier_quotient_eq_iff,`Poincare4D.ActualPrescribedOpenQuotient.actual_open_quotient_realization,`Poincare4D.ActualPrescribedOpenQuotient.sameHPrescribedOpenQuotientTarget_holds,`Poincare4D.ActualPrescribedOpenQuotient.prescribed_open_quotient_expanded_raw_consumer,`Poincare4D.ActualPrescribedQuotientNextSpec.same_zero_disk_open_quotient_consumer] do
    unless env.contains n do throwError "Missing exact producer/consumer {n}"
    liftIO <| IO.println s!"EXACT_CONSUMER\t{n}"
  liftIO <| IO.println "PRESCRIBED_OPEN_QUOTIENT_FINAL_EXACT_RAW_OPEN_IMAGE_FRONTIER_SAME_Z_PASS"
#print axioms Poincare4D.ActualPrescribedOpenQuotient.native_zero_local_diffeomorph
#print axioms Poincare4D.ActualPrescribedOpenQuotient.product_local_diffeomorph_room
#print axioms Poincare4D.ActualPrescribedOpenQuotient.step_source_interior
#print axioms Poincare4D.ActualPrescribedOpenQuotient.nonlinear_kernel
#print axioms Poincare4D.ActualPrescribedOpenQuotient.nonlinear_eq_or_interior
#print axioms Poincare4D.ActualPrescribedOpenQuotient.frontier_quotient_eq_iff
#print axioms Poincare4D.ActualPrescribedOpenQuotient.actual_open_quotient_realization
#print axioms Poincare4D.ActualPrescribedOpenQuotient.sameHPrescribedOpenQuotientTarget_holds
#print axioms Poincare4D.ActualPrescribedOpenQuotient.prescribed_open_quotient_expanded_raw_consumer
#print axioms Poincare4D.ActualPrescribedQuotientNextSpec.same_zero_disk_open_quotient_consumer
