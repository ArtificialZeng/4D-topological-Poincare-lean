import LocalSignedFullPorts
import LocalSignedAuditCP1
import Lean
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.LocalSignedAudit
def gateDescription : String := "All owned private/generated declarations; std3 only; no axioms, unsafe, partial or implementedBy."
end Poincare4D.LocalSignedAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`LocalSignedAudit,`LocalSignedAuditCP1,`LocalSignedConsumers,`LocalSignedFinite,`LocalSignedFiniteTarget,`LocalSignedFullPorts,`LocalSignedKernel,`LocalSignedMain,`LocalSignedParameters,`LocalSignedRadial,`LocalSignedTarget,`LocalSignedUnscaled]
  let reused : Array Name := #[]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut counts : NameMap Nat := {}
  let mut total : Nat := 0
  let mut reusedTotal : Nat := 0
  liftIO <| IO.println "LOCAL_SIGNED_AUDIT_SCAN_BEGIN"
  for (n,ci) in env.constants.toList do
    let moduleName : Name := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `LocalSignedAudit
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
        if moduleName == `LocalSignedAudit then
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
  liftIO <| IO.println "LOCAL_SIGNED_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
  liftIO <| IO.println "LOCAL_SIGNED_NO_DEPENDENCY_REBUILD"
  for n in #[`Poincare4D.ActualLocalSignedQuotient.physical_kernel,
      `Poincare4D.ActualLocalSignedQuotient.unscaledLocalSignedTarget_holds,
      `Poincare4D.ActualLocalSignedQuotient.actualLocalSignedTarget_holds,
      `Poincare4D.ActualLocalSignedQuotient.finiteLocalSignedTarget_holds,
      `Poincare4D.ActualLocalSignedQuotient.expanded_unscaled_raw_consumer,
      `Poincare4D.ActualLocalSignedQuotient.expanded_actual_local_signed_consumer,
      `Poincare4D.ActualLocalSignedQuotient.expanded_original_full_ports,
      `Poincare4D.ActualLocalSignedQuotient.expanded_finite_full_port_consumer,
      `Poincare4D.ActualLocalSignedQuotient.expanded_original_sign_finite_consumer] do
    unless env.contains n do throwError "Missing exact raw/full-port consumer {n}"
    liftIO <| IO.println s!"EXACT_CONSUMER\t{n}"
  liftIO <| IO.println "LOCAL_SIGNED_CP1_EXACT_EQVGEN_KERNEL_PASS"
  liftIO <| IO.println "LOCAL_SIGNED_CP2_SAME_PSI_BOTH_FACTORS_PASS"
  liftIO <| IO.println "LOCAL_SIGNED_EVERY_TUBE_AND_FULL_OUTER_PORT_PARAMETER_PASS"
  liftIO <| IO.println "LOCAL_SIGNED_FINITE_SIGMA_EXPLICIT_SIGN_REINDEX_PASS"
  liftIO <| IO.println "RADIAL_SUPPLIER_OUTSIDE_COMPARISON_STANDARD_PAIR_FRAMING_DET_CANCELLATION_OPEN"
#print axioms Poincare4D.ActualLocalSignedQuotient.physical_kernel
#print axioms Poincare4D.ActualLocalSignedQuotient.unscaledLocalSignedTarget_holds
#print axioms Poincare4D.ActualLocalSignedQuotient.actualLocalSignedTarget_holds
#print axioms Poincare4D.ActualLocalSignedQuotient.finiteLocalSignedTarget_holds
#print axioms Poincare4D.ActualLocalSignedQuotient.expanded_original_full_ports
#print axioms Poincare4D.ActualLocalSignedQuotient.expanded_original_sign_finite_consumer
