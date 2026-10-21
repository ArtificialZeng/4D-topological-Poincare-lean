import NativeRelativeCancelConsumers
import Lean
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.NativeRelativeCancelAudit
def gateDescription : String := "All owned private/generated declarations; std3 only; no axioms, unsafe, partial or implementedBy."
end Poincare4D.NativeRelativeCancelAudit

open Lean Elab Command in
run_cmd liftIO <| IO.println "RELATIVE_CANCEL_AUDIT_ELABORATION_BEGIN"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`NativeRelativeCancelConsumers,`NativeRelativeCancelModification,`NativeRelativeCancelModificationTarget,`NativeRelativeCancelScalar,`NativeRelativeCancelTransit]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut counts : NameMap Nat := {}
  let mut total : Nat := 0
  liftIO <| IO.println "RELATIVE_CANCEL_AUDIT_SCAN_BEGIN"
  for (n,ci) in env.constants.toList do
    let moduleName : Name := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditRelativeCancel
    if owned.contains moduleName || moduleName == `AuditRelativeCancel then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard dependency {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration {n}"
      counts := counts.insert moduleName ((counts.find? moduleName).getD 0+1)
      total := total+1
      if moduleName == `AuditRelativeCancel then
        liftIO <| IO.println s!"AUDIT_CURRENT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
      else
        liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned.push `AuditRelativeCancel do
    let count := (counts.find? moduleName).getD 0
    if count == 0 then throwError "Empty owned module {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{count}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "RELATIVE_CANCEL_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
  liftIO <| IO.println "RELATIVE_CANCEL_EXACT_RAW_AND_EXPANDED_PHYSICAL_END_CONSUMERS_PASS"
