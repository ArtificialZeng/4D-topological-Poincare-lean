import InsidePCollision
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TwistIncidenceNextTarget, `ModelBaselineIntersection, `InsidePCollision, `AuditIncidenceCP1]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditIncidenceCP1
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration: {n}"
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditIncidenceCP1
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Axiom/unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}, {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert m (counts.getD m 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && m != `AuditIncidenceCP1 then throwError "Unaudited module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,c) in #[
    (`Poincare4D.ActualTwistIncidenceLedger.modelBaselineIntersectionTarget_holds,`Poincare4D.ActualTwistIncidenceLedger.complete_baseline_intersection),
    (`Poincare4D.ActualTwistIncidenceLedger.insidePCollisionTarget_holds,`Poincare4D.ActualTwistIncidenceLedger.modelBaselineIntersectionTarget_holds),
    (`Poincare4D.ActualTwistIncidenceLedger.insidePCollisionTarget_holds,`Poincare4D.ActualOriginalDiskIsolation.collar_collision_iff)] do
    let some ci := env.find? n | throwError "Missing actual declaration {n}"
    let value ← match ci with
      | .thmInfo i => pure i.value
      | .defnInfo i => pure i.value
      | _ => throwError "Expected actual body {n}"
    unless value.getUsedConstants.contains c do throwError "Missing actual edge {n}, {c}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "ACTUAL_BOTH_SIGN_MODEL_AND_EXACT_INSIDE_P_CLASSIFIER_STD3_SAFETY_PASS"
  liftIO <| IO.println "ACTUAL_ORIGINAL_SOURCE_POINT_AND_PATCH_BASELINE_IFF_PASS"
  liftIO <| IO.println "NO_GLOBAL_SELFPAIRS_OR_NEW_CROSSING_SIGN_CLAIM"
