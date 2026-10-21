import NativeNegativeDualConsumers
import Lean
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.NativeNegativeDualAudit
def gateDescription : String := "All owned private/generated declarations; std3 only; no axioms, unsafe, partial or implementedBy."
end Poincare4D.NativeNegativeDualAudit

open Lean Elab Command in
run_cmd liftIO <| IO.println "NEGATIVE_DUAL_AUDIT_ELABORATION_BEGIN"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`NativeNegativeDualChartCheckpoint,`NativeNegativeDualCharts,`NativeNegativeDualConsumers,`NativeNegativeDualCoordinates,`NativeNegativeDualFinal,`NativeNegativeDualFlow,`NativeNegativeDualReference,`NativeNegativeDualStrip,`NativeNegativeDualTarget]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut counts : NameMap Nat := {}
  let mut total : Nat := 0
  liftIO <| IO.println "NEGATIVE_DUAL_AUDIT_SCAN_BEGIN"
  for (n,ci) in env.constants.toList do
    let moduleName : Name := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditNegativeDual
    if owned.contains moduleName || moduleName == `AuditNegativeDual then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard dependency {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration {n}"
      counts := counts.insert moduleName ((counts.find? moduleName).getD 0+1)
      total := total+1
      if moduleName == `AuditNegativeDual then
        liftIO <| IO.println s!"AUDIT_CURRENT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
      else
        liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned.push `AuditNegativeDual do
    let count := (counts.find? moduleName).getD 0
    if count == 0 then throwError "Empty owned module {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{count}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "NEGATIVE_DUAL_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
  liftIO <| IO.println "NEGATIVE_DUAL_EXACT_RAW_EXPANDED_AND_GIVEN_HIGH_PAIR_CONSUMERS_PASS"
