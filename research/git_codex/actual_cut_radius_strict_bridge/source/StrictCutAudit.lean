import StrictCutConsumers
import Lean
set_option autoImplicit false
set_option maxHeartbeats 600000
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`StrictCutTarget, `StrictCutRawTarget, `StrictCutCore, `StrictCutConsumers]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : NameMap Nat := {}
  let mut total := 0
  for (n,ci) in env.constants.toList do
    let mn := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `StrictCutAudit
    if mn == `StrictCutAudit then throwError "Audit introduced declaration {n}"
    if owned.contains mn then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard dependency {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden declaration {n}"
      total := total+1
      counts := counts.insert mn ((counts.find? mn).getD 0+1)
      liftIO <| IO.println s!"AUDIT\t{mn}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for mn in owned do
    let n := (counts.find? mn).getD 0
    if n == 0 then throwError "Empty module {mn}"
    liftIO <| IO.println s!"MODULE\t{mn}\t{n}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftTermElabM do
    for (p,t) in #[(
      `Poincare4D.ActualCutRadiusStrictBridge.strictCutAtRadiusTarget_holds,
      `Poincare4D.ActualCutRadiusStrictBridge.strictCutAtRadiusTarget),
      (`Poincare4D.ActualCutRadiusStrictBridge.strictRealizedCutTarget_holds,
      `Poincare4D.ActualCutRadiusStrictBridge.strictRealizedCutTarget),
      (`Poincare4D.ActualCutRadiusStrictBridge.exact_prescribed_radius_consumer,
      `Poincare4D.ActualCutRadiusStrictBridge.strictCutAtRadiusTarget),
      (`Poincare4D.ActualCutRadiusStrictBridge.exact_same_G_strict_consumer,
      `Poincare4D.ActualCutRadiusStrictBridge.strictRealizedCutTarget),
      (`Poincare4D.ActualCutRadiusStrictBridge.expanded_original_strict_cut_consumer,
      `Poincare4D.ActualCutRadiusStrictBridge.rawStrictRealizedCutTarget)] do
      let ty ← Lean.Meta.inferType (mkConst p)
      unless ← Lean.Meta.isDefEq ty (mkConst t) do throwError "Target mismatch {p}"
  liftIO <| IO.println "EXACT_FIXED_RADIUS_SAME_G_AND_ORIGINAL_RAW_TYPES_PASS"
  liftIO <| IO.println "STRICT_CUT_ALL_OWNED_STD3_SAFETY_PASS; AUDIT_ZERO_DECLARATIONS"
#print axioms Poincare4D.ActualCutRadiusStrictBridge.strictCutAtRadiusTarget_holds
#print axioms Poincare4D.ActualCutRadiusStrictBridge.expanded_original_strict_cut_consumer
#print axioms Poincare4D.ActualCutRadiusStrictBridge.empty_representatives_still_strict
