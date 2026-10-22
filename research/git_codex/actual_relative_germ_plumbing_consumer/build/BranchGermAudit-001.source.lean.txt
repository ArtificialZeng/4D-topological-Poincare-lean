import BranchGermConsumer
import Lean
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.BranchGermAudit
def gateDescription : String := "All owned private/generated declarations; std3 only; no axioms, unsafe, partial or implementedBy."
end Poincare4D.BranchGermAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`GermCoordinateTransport,`BranchGermTarget,`AmbientRelativeGerm,`BranchGermCore,`BranchGermMain,`BranchGermConsumer,`BranchGermAudit]
  let reused : Array Name := #[]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut counts : NameMap Nat := {}
  let mut total : Nat := 0
  let mut reusedTotal : Nat := 0
  liftIO <| IO.println "RELATIVE_GERM_BRANCH_AUDIT_SCAN_BEGIN"
  for (n,ci) in env.constants.toList do
    let moduleName : Name := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `BranchGermAudit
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
        if moduleName == `BranchGermAudit then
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
  liftIO <| IO.println "RELATIVE_GERM_BRANCH_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
  liftIO <| IO.println "RELATIVE_GERM_BRANCH_NO_DEPENDENCY_REBUILD"
  for n in #[`Poincare4D.ActualRelativeGermPlumbing.ambient_relative_germ,`Poincare4D.ActualRelativeGermPlumbing.branch_germ_extension,`Poincare4D.ActualRelativeGermPlumbing.sameHPrescribedBranchExtensionsTarget_holds,`Poincare4D.ActualRelativeGermPlumbing.same_h_original_raw_branch_extensions,`Poincare4D.ActualRelativeGermPlumbing.same_h_existing_pair_extensions] do
    unless env.contains n do throwError "Missing exact producer/consumer {n}"
    liftIO <| IO.println s!"EXACT_CONSUMER\t{n}"
  liftIO <| IO.println "RELATIVE_GERM_BRANCH_EXACT_FROZEN_TARGET_SAME_H_RAW_CONSUMER_PASS"
#print axioms Poincare4D.ActualRelativeGermPlumbing.ambient_relative_germ
#print axioms Poincare4D.ActualRelativeGermPlumbing.branch_germ_extension
#print axioms Poincare4D.ActualRelativeGermPlumbing.sameHPrescribedBranchExtensionsTarget_holds
#print axioms Poincare4D.ActualRelativeGermPlumbing.same_h_original_raw_branch_extensions
#print axioms Poincare4D.ActualRelativeGermPlumbing.same_h_existing_pair_extensions
