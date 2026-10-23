import EdgeAndPortRaw
import EdgeAndPortConsumer
import Lean
set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let ndr ← getConstInfo `Poincare4D.ActualEdgeAndPortNDR.actualEdgeAndPortNDRTarget_holds
    let ndrRaw ← getConstInfo `Poincare4D.ActualEdgeAndPortNDR.raw_actualEdgeAndPortNDRTarget
    let block ← getConstInfo `Poincare4D.ActualEdgeAndPortNDR.actualEdgeAndPortBlockTarget_holds
    let blockRaw ← getConstInfo `Poincare4D.ActualEdgeAndPortNDR.raw_actualEdgeAndPortBlockTarget
    unless ← Meta.isDefEq ndr.type ndrRaw.type do throwError "Full literal NDR raw mismatch"
    unless ← Meta.isDefEq block.type blockRaw.type do throwError "Full literal block raw mismatch"
    unless ← Meta.isDefEq ndr.type (mkConst `Poincare4D.ActualEdgeAndPortNDR.actualEdgeAndPortNDRTarget) do
      throwError "Frozen NDR target mismatch"
    unless ← Meta.isDefEq block.type (mkConst `Poincare4D.ActualEdgeAndPortNDR.actualEdgeAndPortBlockTarget) do
      throwError "Frozen block target mismatch"
  let env := (← getEnv).setExporting false
  let required : Array Name := #[`EdgeAndPortNDRTarget, `EdgeAndPortRawType, `EdgeAndPortInputResidents, `EdgeAndPortLocal, `EdgeAndPortNDRMain, `EdgeAndPortBlockGeometry, `EdgeAndPortBlockMain, `EdgeAndPortConsumer, `EdgeAndPortRaw]
  let owned := required ++ #[`AuditEdgeAndPortNDR]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let mut privateCount := 0
  let mut generatedCount := 0
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditEdgeAndPortNDR
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration: {n}"
      counts := counts.insert m (counts.getD m 0 + 1)
      total := total + 1
      if isPrivateName n then privateCount := privateCount + 1
      if n.isInternalDetail then generatedCount := generatedCount + 1
      liftIO <| IO.println s!"AUDIT\t{m}\t{n}\tprivate={isPrivateName n}\tgenerated={n.isInternalDetail}\t{axs}"
  for name in required do
    if counts.getD name 0 == 0 then throwError "Empty owned module: {name}"
    liftIO <| IO.println s!"MODULE\t{name}\t{counts.getD name 0}"
  liftIO <| IO.println s!"ALL\t{total}\tPRIVATE\t{privateCount}\tGENERATED\t{generatedCount}"
  liftIO <| IO.println "ACTUAL_EDGE_AND_PORT_NDR_TWO_FULL_RAW_STD3_SAFETY_PASS"
