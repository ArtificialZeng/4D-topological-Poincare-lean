import ExpandedLedgerConsumer
import AuditIncidenceCP1
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TwistIncidenceNextTarget, `ModelBaselineIntersection, `InsidePCollision, `RetainedSignedLedger, `ExpandedLedgerConsumer, `AuditIncidenceCP1, `AuditIncidenceLedger]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditIncidenceLedger
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration: {n}"
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditIncidenceLedger
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Axiom/unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}, {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert m (counts.getD m 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && !(#[`AuditIncidenceLedger,`AuditIncidenceCP1].contains m) then throwError "Unaudited module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,c) in #[
    (`Poincare4D.ActualTwistIncidenceLedger.modelBaselineIntersectionTarget_holds,`Poincare4D.ActualTwistIncidenceLedger.complete_baseline_intersection),
    (`Poincare4D.ActualTwistIncidenceLedger.insidePCollisionTarget_holds,`Poincare4D.ActualTwistIncidenceLedger.modelBaselineIntersectionTarget_holds),
    (`Poincare4D.ActualTwistIncidenceLedger.insidePCollisionTarget_holds,`Poincare4D.ActualOriginalDiskIsolation.collar_collision_iff),
    (`Poincare4D.ActualTwistIncidenceLedger.retainedSignedIsolationLedgerTarget_holds,`Poincare4D.ActualTwistInsertionDispatch.retainedSignedMidpointTarget_holds),
    (`Poincare4D.ActualTwistIncidenceLedger.retainedSignedIsolationLedgerTarget_holds,`Poincare4D.ActualNativeTwistRoomFull.native_room),
    (`Poincare4D.ActualTwistIncidenceLedger.retainedSignedIsolationLedgerTarget_holds,`Poincare4D.ActualOriginalDiskIsolation.original_exterior_isolation),
    (`Poincare4D.ActualTwistIncidenceLedger.retainedSignedIsolationLedgerTarget_holds,`Poincare4D.ActualTwistIncidenceLedger.other_sheet_closed),
    (`Poincare4D.ActualTwistIncidenceLedger.retainedSignedIsolationLedgerTarget_holds,`Poincare4D.ActualNativeTwistFitting.fullNativeTwistFittingTarget_holds),
    (`Poincare4D.ActualTwistIncidenceLedger.retainedSignedIsolationLedgerTarget_holds,`Poincare4D.ActualTwistIncidenceLedger.insidePCollisionTarget_holds),
    (`Poincare4D.ActualTwistIncidenceLedger.exact_model_raw_consumer,`Poincare4D.ActualTwistIncidenceLedger.modelBaselineIntersectionTarget_holds),
    (`Poincare4D.ActualTwistIncidenceLedger.exact_inside_P_raw_consumer,`Poincare4D.ActualTwistIncidenceLedger.insidePCollisionTarget_holds),
    (`Poincare4D.ActualTwistIncidenceLedger.exact_retained_signed_ledger_expanded_consumer,`Poincare4D.ActualTwistIncidenceLedger.retainedSignedIsolationLedgerTarget_holds)] do
    let some ci := env.find? n | throwError "Missing actual declaration {n}"
    let value ← match ci with
      | .thmInfo i => pure i.value
      | .defnInfo i => pure i.value
      | _ => throwError "Expected actual body {n}"
    unless value.getUsedConstants.contains c do throwError "Missing actual edge {n}, {c}"
  for (n,m) in #[
    (`Poincare4D.ActualTwistInsertionDispatch.retainedSignedMidpointTarget_holds,`RetainedFamilyMidpoint),
    (`Poincare4D.ActualNativeTwistRoomFull.native_room,`NativeRoomAssembly),
    (`Poincare4D.ActualNativeTwistFitting.fullNativeTwistFittingTarget_holds,`OriginalGermCore),
    (`Poincare4D.ActualOriginalDiskIsolation.collar_collision_iff,`CollarCollisionReadout)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing sealed supplier {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Sealed API shadowed {n}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "ALL_THREE_UNCHANGED_INCIDENCE_TARGETS_AND_EXPANDED_CONSUMERS_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "RETAINED_SAME_A_WHOLE_OTHER_SHEET_AND_ALL_OLD_SOURCE_COLLISION_IFF_PASS"
  liftIO <| IO.println "NO_GLOBAL_SELFPAIRS_OR_NEW_CROSSING_SIGN_CLAIM"
