import TwoRadiusBoundary
import Lean
set_option autoImplicit false
set_option maxHeartbeats 600000
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`TwoRadiusTarget, `TwoRadiusArithmetic,
    `TwoRadiusCore, `TwoRadiusFinal, `TwoRadiusBoundaryTarget, `TwoRadiusBoundary]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : NameMap Nat := {}
  let mut total := 0
  for (n,ci) in env.constants.toList do
    let mn := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `TwoRadiusBoundaryAudit
    if mn == `TwoRadiusBoundaryAudit then throwError "Audit introduced declaration {n}"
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
    let ty ← Lean.Meta.inferType (mkConst `Poincare4D.TwoRadiusRadial.twoRadiusBoundaryTarget_holds)
    unless ← Lean.Meta.isDefEq ty (mkConst `Poincare4D.TwoRadiusRadial.twoRadiusBoundaryTarget) do
      throwError "Final raw target mismatch"
  liftIO <| IO.println "ACTUAL_TWO_RADIUS_BOUNDARY_RAW_TARGET_ALL_OWNED_STD3_SAFETY_PASS"
#print axioms Poincare4D.TwoRadiusRadial.twoRadiusBoundaryTarget_holds
#print axioms Poincare4D.TwoRadiusRadial.twoRadiusRadial_expanded
#print axioms Poincare4D.TwoRadiusRadial.exists_original_plumbing_radial

#print axioms Poincare4D.TwoRadiusRadial.exists_original_plumbing_radial_with_boundary
