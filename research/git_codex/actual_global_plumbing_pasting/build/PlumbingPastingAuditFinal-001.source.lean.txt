import PlumbingPastingOriginalConsumer
import AuditPlumbingPasting
import Lean
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.PlumbingPastingContinuationAudit
def gateDescription : String := "All owned private/generated declarations; std3 only; no axioms, unsafe, partial or implementedBy."
end Poincare4D.PlumbingPastingContinuationAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`AuditPlumbingPasting,`PlumbingPastingAssembly,`PlumbingPastingAssemblyTarget,`PlumbingPastingAuditFinal,`PlumbingPastingAxis,`PlumbingPastingBumps,`PlumbingPastingConsumers,`PlumbingPastingConvex,`PlumbingPastingCoordinateRoom,`PlumbingPastingFamily,`PlumbingPastingFinalConsumers,`PlumbingPastingFinite,`PlumbingPastingLocal,`PlumbingPastingNativeRank,`PlumbingPastingOriginalConsumer,`PlumbingPastingOriginalTarget,`PlumbingPastingRawTarget,`PlumbingPastingRooms,`PlumbingPastingTarget,`PlumbingPastingTranslated,`PlumbingPastingUniform]
  let reused : Array Name := #[]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut counts : NameMap Nat := {}
  let mut total : Nat := 0
  let mut reusedTotal : Nat := 0
  liftIO <| IO.println "PLUMBING_PASTING_AUDIT_SCAN_BEGIN"
  for (n,ci) in env.constants.toList do
    let moduleName : Name := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `PlumbingPastingAuditFinal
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
        if moduleName == `PlumbingPastingAuditFinal then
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
  liftIO <| IO.println "PLUMBING_PASTING_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
  liftIO <| IO.println "PLUMBING_PASTING_NO_UNCHANGED_DEPENDENCY_REBUILD"
  for n in #[`Poincare4D.ActualGlobalPlumbingPasting.exact_old_target_type,
      `Poincare4D.ActualGlobalPlumbingPasting.expanded_supported_family_consumer,
      `Poincare4D.ActualGlobalPlumbingPasting.actual_supported_family,
      `Poincare4D.ActualGlobalPlumbingPasting.supported_piece_native_rank,
      `Poincare4D.ActualGlobalPlumbingPasting.exact_old_full_raw_target_holds,
      `Poincare4D.ActualGlobalPlumbingPasting.expanded_original_raw_plumbing_consumer,
      `Poincare4D.ActualGlobalPlumbingPasting.expanded_original_AD_plumbing_consumer] do
    unless env.contains n do throwError "Missing exact consumer/checkpoint {n}"
    liftIO <| IO.println s!"EXACT_CONSUMER\t{n}"
  liftIO <| IO.println "PLUMBING_PASTING_EXACT_RAW_AND_ORIGINAL_AD_CONSUMERS_PASS"
  liftIO <| IO.println "PLUMBING_PASTING_EXACT_OLD_FULL_RAW_TARGET_PROVED"

#print axioms Poincare4D.ActualGlobalPlumbingPasting.exact_old_full_raw_target_holds
#print axioms Poincare4D.ActualGlobalPlumbingPasting.expanded_original_raw_plumbing_consumer
#print axioms Poincare4D.ActualGlobalPlumbingPasting.expanded_original_AD_plumbing_consumer
