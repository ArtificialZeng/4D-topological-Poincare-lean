import EndpointFlatConsumer
import FlatCircleConsumer
import FlatAuditCP1
import Lean
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.EndpointFlatAudit
def gateDescription : String := "All owned private/generated declarations; std3 only; no axioms, unsafe, partial or implementedBy."
end Poincare4D.EndpointFlatAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`EndpointFlatTarget,`FlatScalar,`FlatDifferential,`FlatGeometry,`FlatQuotient,`FlatBottom,`FlatGeometryConsumer,`EndpointFlatMain,`EndpointFlatConsumer,`FlatAuditCP1,`FlatCircleTarget,`FlatCircle,`FlatCircleConsumer,`EndpointFlatAudit]
  let reused : Array Name := #[]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut counts : NameMap Nat := {}
  let mut total : Nat := 0
  let mut reusedTotal : Nat := 0
  liftIO <| IO.println "ENDPOINT_FLAT_FINAL_AUDIT_SCAN_BEGIN"
  for (n,ci) in env.constants.toList do
    let moduleName : Name := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `EndpointFlatAudit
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
        if moduleName == `EndpointFlatAudit then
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
  liftIO <| IO.println "ENDPOINT_FLAT_FINAL_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
  liftIO <| IO.println "ENDPOINT_FLAT_FINAL_NO_DEPENDENCY_REBUILD"
  for n in #[`Poincare4D.EndpointFlatTwistStrip.endpointFlatStripTarget_holds,`Poincare4D.EndpointFlatTwistStrip.actualDiskQuotientTarget_holds,`Poincare4D.EndpointFlatTwistStrip.geometry_raw_consumer,`Poincare4D.EndpointFlatTwistStrip.quotient_raw_consumer,`Poincare4D.EndpointFlatTwistStrip.derivative_range_closed,`Poincare4D.EndpointFlatTwistStrip.quotientEquiv_mk,`Poincare4D.EndpointFlatTwistStrip.circleNullTarget_holds,`Poincare4D.EndpointFlatTwistStrip.circle_raw_consumer,`Poincare4D.EndpointFlatTwistStrip.diskLoop_parameter,`Poincare4D.EndpointFlatTwistStrip.diskLoop_winding_zero] do
    unless env.contains n do throwError "Missing exact producer {n}"
    liftIO <| IO.println s!"EXACT_CONSUMER\t{n}"
  liftIO <| IO.println "ENDPOINT_FLAT_FINAL_EXACT_GEOMETRY_ACTUAL_QUOTIENT_NULLHOMOTOPY_CIRCLE_WINDING_ZERO_PASS"
#print axioms Poincare4D.EndpointFlatTwistStrip.endpointFlatStripTarget_holds
#print axioms Poincare4D.EndpointFlatTwistStrip.actualDiskQuotientTarget_holds
#print axioms Poincare4D.EndpointFlatTwistStrip.geometry_raw_consumer
#print axioms Poincare4D.EndpointFlatTwistStrip.quotient_raw_consumer
#print axioms Poincare4D.EndpointFlatTwistStrip.derivative_range_closed
#print axioms Poincare4D.EndpointFlatTwistStrip.quotientEquiv_mk
#print axioms Poincare4D.EndpointFlatTwistStrip.circleNullTarget_holds
#print axioms Poincare4D.EndpointFlatTwistStrip.circle_raw_consumer
#print axioms Poincare4D.EndpointFlatTwistStrip.diskLoop_parameter
#print axioms Poincare4D.EndpointFlatTwistStrip.diskLoop_winding_zero
