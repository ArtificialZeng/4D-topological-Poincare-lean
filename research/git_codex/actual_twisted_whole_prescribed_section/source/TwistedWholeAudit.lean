import TwistedWholeConsumer
import Lean
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.TwistedWholeAudit
def gateDescription : String := "All owned private/generated declarations; std3 only; no axioms, unsafe, partial or implementedBy."
end Poincare4D.TwistedWholeAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`TwistedWholeTarget,`WholeAPI,`WholeCanonical,`WholeUnchanged,`WholeSourceChain,`WholeChanged,`TwistedWholeMain,`TwistedWholeConsumer,`TwistedWholeAudit]
  let reused : Array Name := #[]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut counts : NameMap Nat := {}
  let mut total : Nat := 0
  let mut reusedTotal : Nat := 0
  liftIO <| IO.println "TWISTED_WHOLE_FINAL_AUDIT_SCAN_BEGIN"
  for (n,ci) in env.constants.toList do
    let moduleName : Name := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `TwistedWholeAudit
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
        if moduleName == `TwistedWholeAudit then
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
  liftIO <| IO.println "TWISTED_WHOLE_FINAL_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
  liftIO <| IO.println "TWISTED_WHOLE_FINAL_NO_DEPENDENCY_REBUILD"
  for n in #[`Poincare4D.ActualTwistedWholePrescribedSection.twistedWholePrescribedSectionTarget_holds,`Poincare4D.ActualTwistedWholePrescribedSection.twisted_whole_expanded_consumer,`Poincare4D.ActualTwistedWholePrescribedSection.canonical_whole_both_signs_consumer,`Poincare4D.ActualTwistedWholePrescribedSection.canonical_literal_theta,`Poincare4D.ActualTwistedWholePrescribedSection.canonical_normal_equal,`Poincare4D.ActualTwistedWholePrescribedSection.literal_lower_middle,`Poincare4D.ActualTwistedWholePrescribedSection.inverseSource_lowerFrontier,`Poincare4D.ActualTwistedWholePrescribedSection.inverseSource_smooth,`Poincare4D.ActualTwistedWholePrescribedSection.changed_nonzero,`Poincare4D.ActualTwistedWholePrescribedSection.unchanged_nonzero,`Poincare4D.ActualTwistedWholePrescribedSection.quotient_nonzero_germ,`Poincare4D.ActualTwistedWholePrescribedSection.quotient_nonzero_composite,`Poincare4D.ActualTwistedWholePrescribedSection.transported_native_continuous] do
    unless env.contains n do throwError "Missing exact producer {n}"
    liftIO <| IO.println s!"EXACT_CONSUMER\t{n}"
  liftIO <| IO.println "TWISTED_WHOLE_FINAL_EXACT_NATIVE_BOTH_SIGNS_SAME_WHOLE_THETA_PASS"
#print axioms Poincare4D.ActualTwistedWholePrescribedSection.twistedWholePrescribedSectionTarget_holds
#print axioms Poincare4D.ActualTwistedWholePrescribedSection.twisted_whole_expanded_consumer
#print axioms Poincare4D.ActualTwistedWholePrescribedSection.canonical_whole_both_signs_consumer
#print axioms Poincare4D.ActualTwistedWholePrescribedSection.canonical_literal_theta
#print axioms Poincare4D.ActualTwistedWholePrescribedSection.canonical_normal_equal
#print axioms Poincare4D.ActualTwistedWholePrescribedSection.literal_lower_middle
#print axioms Poincare4D.ActualTwistedWholePrescribedSection.inverseSource_lowerFrontier
#print axioms Poincare4D.ActualTwistedWholePrescribedSection.inverseSource_smooth
#print axioms Poincare4D.ActualTwistedWholePrescribedSection.changed_nonzero
#print axioms Poincare4D.ActualTwistedWholePrescribedSection.unchanged_nonzero
#print axioms Poincare4D.ActualTwistedWholePrescribedSection.quotient_nonzero_germ
#print axioms Poincare4D.ActualTwistedWholePrescribedSection.quotient_nonzero_composite
#print axioms Poincare4D.ActualTwistedWholePrescribedSection.transported_native_continuous
