import FullMarkedCoreConsumer
import Lean
set_option autoImplicit false
set_option maxHeartbeats 600000
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`MarkedOriginalCoreTarget, `MarkedOriginalCore, `CanonicalMarkedCoreTarget, `CanonicalMarkedCore, `FullMarkedCoreTarget, `FullMarkedCore, `FullMarkedCoreConsumer]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : NameMap Nat := {}
  let mut total := 0
  for (n,ci) in env.constants.toList do
    let mn := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `MarkedOriginalCoreAudit
    if mn == `MarkedOriginalCoreAudit then throwError "Audit introduced declaration {n}"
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
    for (proof,target) in [
      (`Poincare4D.ActualMarkedOriginalCoreAssembly.markedOriginalCoreTarget_holds,
       `Poincare4D.ActualMarkedOriginalCoreAssembly.markedOriginalCoreTarget),
      (`Poincare4D.ActualMarkedOriginalCoreAssembly.canonicalMarkedCoreTarget_holds,
       `Poincare4D.ActualMarkedOriginalCoreAssembly.canonicalMarkedCoreTarget),
      (`Poincare4D.ActualFullLevelMarkedCore.fullLevelMarkedCoreTarget_holds,
       `Poincare4D.ActualFullLevelMarkedCore.fullLevelMarkedCoreTarget),
      (`Poincare4D.ActualFullLevelMarkedCore.fullLevelMarkedCore_expanded,
       `Poincare4D.ActualFullLevelMarkedCore.fullLevelMarkedCoreTarget)] do
      let ty ← Lean.Meta.inferType (mkConst proof)
      unless ← Lean.Meta.isDefEq ty (mkConst target) do
        throwError "Raw whole cut target mismatch {proof}"
  liftIO <| IO.println "EXACT_SAME_FULL_MARKED_CORE_RAW_TARGETS_PASS"
  liftIO <| IO.println "ACTUAL_MARKED_ORIGINAL_CORE_ALL_OWNED_STD3_SAFETY_PASS"
