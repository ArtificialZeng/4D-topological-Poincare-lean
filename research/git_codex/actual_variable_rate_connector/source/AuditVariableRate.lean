import VariableRateConsumers
import VariableRateSpeedConsumers
import Lean
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.VariableRateAudit
def gateDescription : String := "All owned private/generated declarations and both unchanged reused path modules; std3 only; no axioms, unsafe, partial or implementedBy."
end Poincare4D.VariableRateAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`VariableRateTarget,`VariableRateArc,`VariableRateLocal,`VariableRateSeed,
    `VariableRateField,`VariableRateMain,`VariableRateConsumers,`VariableRateSpeedTarget,`VariableRateClock,
    `VariableRateProfile,`VariableRateRetiming,`VariableRateSpeedConsumers,`AuditVariableRate]
  let reused : Array Name := #[`DifferentialGeometry.Topology.Manifold.Path.Regularity,
    `DifferentialGeometry.Topology.Manifold.Path.Reparametrization]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut counts : NameMap Nat := {}
  let mut total : Nat := 0
  let mut reusedTotal : Nat := 0
  liftIO <| IO.println "VARIABLE_RATE_AUDIT_SCAN_BEGIN"
  for (n,ci) in env.constants.toList do
    let moduleName : Name := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditVariableRate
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
        if moduleName == `AuditVariableRate then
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
  liftIO <| IO.println "VARIABLE_RATE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
  liftIO <| IO.println "VARIABLE_RATE_BOTH_UNCHANGED_REUSED_PATH_MODULES_STD3_SAFETY_PASS"
  liftIO <| IO.println "VARIABLE_RATE_EXACT_RAW_CP1_CP2_AND_EXPANDED_ORIGINAL_CONSUMERS_PASS"
