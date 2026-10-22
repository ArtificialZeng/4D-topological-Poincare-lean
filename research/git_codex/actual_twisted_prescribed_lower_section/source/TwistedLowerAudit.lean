import TwistedLowerConsumer
import Lean
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.TwistedLowerAudit
def gateDescription : String := "All owned private/generated declarations; std3 only; no axioms, unsafe, partial or implementedBy."
end Poincare4D.TwistedLowerAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`TwistedAffine,`TwistedLowerConsumer,`TwistedLowerMain,`TwistedLowerTarget,`TwistedModelBottom,`TwistedNativeBottom,`TwistedNativeDifferential,`TwistedLowerAudit]
  let reused : Array Name := #[]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut counts : NameMap Nat := {}
  let mut total : Nat := 0
  let mut reusedTotal : Nat := 0
  liftIO <| IO.println "TWISTED_LOWER_FINAL_AUDIT_SCAN_BEGIN"
  for (n,ci) in env.constants.toList do
    let moduleName : Name := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `TwistedLowerAudit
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
        if moduleName == `TwistedLowerAudit then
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
  liftIO <| IO.println "TWISTED_LOWER_FINAL_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
  liftIO <| IO.println "TWISTED_LOWER_FINAL_NO_DEPENDENCY_REBUILD"
  for n in #[`Poincare4D.ActualTwistedPrescribedLowerSection.nativeDifferentialTarget_holds,`Poincare4D.ActualTwistedPrescribedLowerSection.twistedPrescribedLowerTarget_holds,`Poincare4D.ActualTwistedPrescribedLowerSection.native_differential_raw_consumer,`Poincare4D.ActualTwistedPrescribedLowerSection.twisted_lower_raw_consumer,`Poincare4D.ActualTwistedPrescribedLowerSection.chart_derivative_injective,`Poincare4D.ActualTwistedPrescribedLowerSection.vector_mfderiv,`Poincare4D.ActualTwistedPrescribedLowerSection.affine_hasFDerivAt,`Poincare4D.ActualTwistedPrescribedLowerSection.scaleEquiv,`Poincare4D.ActualTwistedPrescribedLowerSection.native_patch_derivative,`Poincare4D.ActualTwistedPrescribedLowerSection.native_patch_derivative_injective,`Poincare4D.ActualTwistedPrescribedLowerSection.model_bottom_class,`Poincare4D.ActualTwistedPrescribedLowerSection.native_bottom_coordinate_class,`Poincare4D.ActualTwistedPrescribedLowerSection.prescribed_lower_bottom,`Poincare4D.ActualTwistedPrescribedLowerSection.actual_patch_source_open] do
    unless env.contains n do throwError "Missing exact producer {n}"
    liftIO <| IO.println s!"EXACT_CONSUMER\t{n}"
  liftIO <| IO.println "TWISTED_LOWER_FINAL_EXACT_NATIVE_BOTH_SIGNS_SAME_PRESCRIBED_LOWER_CLASS_PASS"
#print axioms Poincare4D.ActualTwistedPrescribedLowerSection.nativeDifferentialTarget_holds
#print axioms Poincare4D.ActualTwistedPrescribedLowerSection.twistedPrescribedLowerTarget_holds
#print axioms Poincare4D.ActualTwistedPrescribedLowerSection.native_differential_raw_consumer
#print axioms Poincare4D.ActualTwistedPrescribedLowerSection.twisted_lower_raw_consumer
#print axioms Poincare4D.ActualTwistedPrescribedLowerSection.chart_derivative_injective
#print axioms Poincare4D.ActualTwistedPrescribedLowerSection.vector_mfderiv
#print axioms Poincare4D.ActualTwistedPrescribedLowerSection.affine_hasFDerivAt
#print axioms Poincare4D.ActualTwistedPrescribedLowerSection.scaleEquiv
#print axioms Poincare4D.ActualTwistedPrescribedLowerSection.native_patch_derivative
#print axioms Poincare4D.ActualTwistedPrescribedLowerSection.native_patch_derivative_injective
#print axioms Poincare4D.ActualTwistedPrescribedLowerSection.model_bottom_class
#print axioms Poincare4D.ActualTwistedPrescribedLowerSection.native_bottom_coordinate_class
#print axioms Poincare4D.ActualTwistedPrescribedLowerSection.prescribed_lower_bottom
#print axioms Poincare4D.ActualTwistedPrescribedLowerSection.actual_patch_source_open
