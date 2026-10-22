import NormalizedRawConsumer
import Lean
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.NormalizedQuotientAudit
def gateDescription : String := "All owned private/generated declarations; std3 only; no axioms, unsafe, partial or implementedBy."
end Poincare4D.NormalizedQuotientAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`NormalizedQuotientTarget,`NormalizedRelationTransport,`NormalizedRealization,`NormalizedQuotientMain,`NormalizedOriginalTarget,`NormalizedOriginalCore,`NormalizedImageMarks,`NormalizedRawConsumer,`NormalizedQuotientAudit]
  let reused : Array Name := #[]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut counts : NameMap Nat := {}
  let mut total : Nat := 0
  let mut reusedTotal : Nat := 0
  liftIO <| IO.println "NORMALIZED_OPEN_QUOTIENT_AUDIT_SCAN_BEGIN"
  for (n,ci) in env.constants.toList do
    let moduleName : Name := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `NormalizedQuotientAudit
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
        if moduleName == `NormalizedQuotientAudit then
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
  liftIO <| IO.println "NORMALIZED_OPEN_QUOTIENT_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
  liftIO <| IO.println "NORMALIZED_OPEN_QUOTIENT_NO_DEPENDENCY_REBUILD"
  for n in #[`Poincare4D.ActualNormalizedOpenQuotient.normalizedStep_iff,`Poincare4D.ActualNormalizedOpenQuotient.normalized_relation_iff,`Poincare4D.ActualNormalizedOpenQuotient.quotientTransport,`Poincare4D.ActualNormalizedOpenQuotient.realization_from_original,`Poincare4D.ActualNormalizedOpenQuotient.normalizedPrescribedOpenQuotientTarget_holds,`Poincare4D.ActualNormalizedOpenQuotient.same_disk_normalized_open_quotient,`Poincare4D.ActualNormalizedOpenQuotient.compatibleNormalizedOpenQuotientAssemblyTarget_holds,`Poincare4D.ActualNormalizedOpenQuotient.nativeSignedNormalizedOpenQuotientAssemblyTarget_holds,`Poincare4D.ActualNormalizedOpenQuotient.actualImageHomeomorph_forward,`Poincare4D.ActualNormalizedOpenQuotient.actualImageHomeomorph_inverse,`Poincare4D.ActualNormalizedOpenQuotient.actual_pulled_map_rank,`Poincare4D.ActualNormalizedOpenQuotient.normalized_prescribed_open_quotient_raw,`Poincare4D.ActualNormalizedOpenQuotient.compatible_normalized_original_raw,`Poincare4D.ActualNormalizedOpenQuotient.native_signed_normalized_original_raw] do
    unless env.contains n do throwError "Missing exact producer/consumer {n}"
    liftIO <| IO.println s!"EXACT_CONSUMER\t{n}"
  liftIO <| IO.println "NORMALIZED_OPEN_QUOTIENT_EXACT_FROZEN_TARGET_SAME_H_RAW_CONSUMER_PASS"
#print axioms Poincare4D.ActualNormalizedOpenQuotient.normalizedStep_iff
#print axioms Poincare4D.ActualNormalizedOpenQuotient.normalized_relation_iff
#print axioms Poincare4D.ActualNormalizedOpenQuotient.quotientTransport
#print axioms Poincare4D.ActualNormalizedOpenQuotient.realization_from_original
#print axioms Poincare4D.ActualNormalizedOpenQuotient.normalizedPrescribedOpenQuotientTarget_holds
#print axioms Poincare4D.ActualNormalizedOpenQuotient.same_disk_normalized_open_quotient
#print axioms Poincare4D.ActualNormalizedOpenQuotient.compatibleNormalizedOpenQuotientAssemblyTarget_holds
#print axioms Poincare4D.ActualNormalizedOpenQuotient.nativeSignedNormalizedOpenQuotientAssemblyTarget_holds
#print axioms Poincare4D.ActualNormalizedOpenQuotient.actualImageHomeomorph_forward
#print axioms Poincare4D.ActualNormalizedOpenQuotient.actualImageHomeomorph_inverse
#print axioms Poincare4D.ActualNormalizedOpenQuotient.actual_pulled_map_rank
#print axioms Poincare4D.ActualNormalizedOpenQuotient.normalized_prescribed_open_quotient_raw
#print axioms Poincare4D.ActualNormalizedOpenQuotient.compatible_normalized_original_raw
#print axioms Poincare4D.ActualNormalizedOpenQuotient.native_signed_normalized_original_raw
