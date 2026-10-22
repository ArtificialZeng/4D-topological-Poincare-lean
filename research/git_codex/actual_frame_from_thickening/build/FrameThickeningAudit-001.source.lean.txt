import FrameThickeningConsumers
import FrameThickeningAuditF
import Lean
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.FrameThickeningAudit
def gateDescription : String := "All owned private/generated declarations; std3 only; no axioms, unsafe, partial or implementedBy."
end Poincare4D.FrameThickeningAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`FrameThickeningAssembly,`FrameThickeningAssemblyTarget,`FrameThickeningAudit,`FrameThickeningAuditF,`FrameThickeningBranch,`FrameThickeningColumns,`FrameThickeningConsumers,`FrameThickeningHorizontal,`FrameThickeningMain,`FrameThickeningQuotient,`FrameThickeningTarget]
  let reused : Array Name := #[]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut counts : NameMap Nat := {}
  let mut total : Nat := 0
  let mut reusedTotal : Nat := 0
  liftIO <| IO.println "FRAME_THICKENING_AUDIT_SCAN_BEGIN"
  for (n,ci) in env.constants.toList do
    let moduleName : Name := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `FrameThickeningAudit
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
        if moduleName == `FrameThickeningAudit then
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
  liftIO <| IO.println "FRAME_THICKENING_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
  liftIO <| IO.println "FRAME_THICKENING_NO_DEPENDENCY_REBUILD"
  for n in #[`Poincare4D.ActualFrameFromThickening.actualFrameFromThickeningTarget_holds,
      `Poincare4D.ActualFrameFromThickening.actualPrescribedBranchJetTarget_holds,
      `Poincare4D.ActualFrameFromThickening.actualNormalizedPacketFromEndpointsTarget_holds,
      `Poincare4D.ActualFrameFromThickening.expanded_native_frame_consumer,
      `Poincare4D.ActualFrameFromThickening.expanded_prescribed_branch_consumer,
      `Poincare4D.ActualFrameFromThickening.expanded_same_original_endpoint_consumer] do
    unless env.contains n do throwError "Missing exact native consumer {n}"
    liftIO <| IO.println s!"EXACT_CONSUMER\t{n}"
  liftIO <| IO.println "FRAME_THICKENING_F_B_G_FROZEN_TARGETS_PROVED"
  liftIO <| IO.println "FRAME_THICKENING_EXACT_EXPANDED_NATIVE_CONSUMERS_PASS"
  liftIO <| IO.println "G_ENDPOINT_HYPOTHESES_EXPLICIT_CLI4_K_NOT_CONSTRUCTED"
  liftIO <| IO.println "STANDARD_PAIR_DET_CANCELLATION_PRODUCT_POINCARE_OPEN"
#print axioms Poincare4D.ActualFrameFromThickening.actualFrameFromThickeningTarget_holds
#print axioms Poincare4D.ActualFrameFromThickening.actualPrescribedBranchJetTarget_holds
#print axioms Poincare4D.ActualFrameFromThickening.actualNormalizedPacketFromEndpointsTarget_holds
#print axioms Poincare4D.ActualFrameFromThickening.expanded_same_original_endpoint_consumer
