import IsolationRaw
import Lean

set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Poincare4D.ActualCompactTubeIsolation
def auditDescription : String := "Actual N4d.2: compact whole-tube isolation; explicit zero-section uniqueness remains input."
end Poincare4D.ActualCompactTubeIsolation

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`IsolationTarget, `IsolationCore, `IsolationRawTarget, `IsolationRaw, `IsolationAudit]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : NameMap Nat := {}
  let mut total := 0
  let mut privateCount := 0
  let mut generatedCount := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `IsolationAudit
    if owned.contains moduleName then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard dependency {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden declaration {n}"
      total := total + 1
      if isPrivateName n then privateCount := privateCount + 1
      if n.isInternalDetail then generatedCount := generatedCount + 1
      counts := counts.insert moduleName ((counts.find? moduleName).getD 0 + 1)
      liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let count := (counts.find? moduleName).getD 0
    if count == 0 then throwError "Empty owned module {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{count}"
  for n in #[`Poincare4D.ActualCompactTubeIsolation.compact_parameter_isolation,
      `Poincare4D.ActualCompactTubeIsolation.compactTubeIsolationTarget_holds,
      `Poincare4D.ActualCompactTubeIsolation.nativeTubeIsolationTarget_holds,
      `Poincare4D.ActualCompactTubeIsolation.cutTubeIsolationRawTarget_holds] do
    unless env.contains n do throwError "Missing original producer {n}"
    liftIO <| IO.println s!"EXACT_CONSUMER\t{n}"
  liftIO <| IO.println s!"COUNT\t{total}\nPRIVATE\t{privateCount}\nGENERATED\t{generatedCount}"
  liftIO <| IO.println "ISOLATION_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
  liftIO <| IO.println "ORIGINAL_N3_N4A_ALL_INCOMING_MARKS_RETAINED"
  liftIO <| IO.println "N5_SINGLETON_STILL_INPUT_OLD_FIXED_RADII_FRAMING_CANCELLATION_OPEN"

#print axioms Poincare4D.ActualCompactTubeIsolation.compact_parameter_isolation
#print axioms Poincare4D.ActualCompactTubeIsolation.compactTubeIsolationTarget_holds
#print axioms Poincare4D.ActualCompactTubeIsolation.nativeTubeIsolationTarget_holds
#print axioms Poincare4D.ActualCompactTubeIsolation.cutTubeIsolationRawTarget_holds
#print Poincare4D.ActualCompactTubeIsolation.cutTubeIsolationRawTarget_holds
