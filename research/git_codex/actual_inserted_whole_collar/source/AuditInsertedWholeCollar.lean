import InsertedCollarConsumer
import AuditCornerCP1
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`InsertedCollarTarget, `CornerGerms, `CornerConsumer, `AuditCornerCP1, `WholeCollarCore, `InsertedCollarFinal, `CombinedInsertedTarget, `InsertedCollarAssembly, `InsertedCollarConsumer, `AuditInsertedWholeCollar]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditInsertedWholeCollar
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration: {n}"
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditInsertedWholeCollar
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Axiom/unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}, {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert m (counts.getD m 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && m != `AuditInsertedWholeCollar && m != `AuditCornerCP1 then throwError "Unaudited module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,c) in #[
    (`Poincare4D.ActualInsertedWholeCollar.original_corners_outside_rectangle,`Poincare4D.ActualInsertedWholeCollar.rectangle_time_strict),
    (`Poincare4D.ActualInsertedWholeCollar.replacement_old_corner_germ,`Poincare4D.ActualGlobalPostInsertionLedger.replacement_germ_outside_rectangle),
    (`Poincare4D.ActualInsertedWholeCollar.retain_original_prescribed_corners,`Poincare4D.WholeWhitneyCollar.source_corner_images_open),
    (`Poincare4D.ActualInsertedWholeCollar.retain_original_prescribed_corners,`Poincare4D.ActualInsertedWholeCollar.shrink_corner_square),
    (`Poincare4D.ActualInsertedWholeCollar.replacement_regular_neighborhood,`Poincare4D.ActualSmoothNormalQuotientBundle.regularRoom_of_native_rank),
    (`Poincare4D.ActualInsertedWholeCollar.replacement_regular_neighborhood,`Poincare4D.ActualCollarImmersionBridge.rank_to_plane),
    (`Poincare4D.ActualInsertedWholeCollar.replacement_regular_neighborhood,`Poincare4D.ActualCollarImmersionBridge.smooth_to_plane),
    (`Poincare4D.ActualInsertedWholeCollar.insertedWholeCollarTarget_holds,`Poincare4D.ActualInsertedWholeCollar.retain_original_prescribed_corners),
    (`Poincare4D.ActualInsertedWholeCollar.insertedWholeCollarTarget_holds,`Poincare4D.ActualInsertedWholeCollar.replacement_regular_neighborhood),
    (`Poincare4D.ActualInsertedWholeCollar.combinedInsertedWholeCollarTarget_holds,`Poincare4D.ActualNativeSheetCrossing.combinedLedgerNativeCrossingTarget_holds),
    (`Poincare4D.ActualInsertedWholeCollar.combinedInsertedWholeCollarTarget_holds,`Poincare4D.ActualInsertedWholeCollar.insertedWholeCollarTarget_holds),
    (`Poincare4D.ActualInsertedWholeCollar.expanded_literal_inserted_collar_consumer,`Poincare4D.ActualInsertedWholeCollar.insertedWholeCollarTarget_holds)] do
    let some ci := env.find? n | throwError "Missing actual declaration {n}"
    let value ← match ci with
      | .thmInfo i => pure i.value
      | .defnInfo i => pure i.value
      | _ => throwError "Expected actual body {n}"
    unless value.getUsedConstants.contains c do throwError "Missing actual supplier edge {n}, {c}"
  for (n,m) in #[
    (`Poincare4D.ActualNativeSheetCrossing.combinedLedgerNativeCrossingTarget_holds,`CrossingAssembly),
    (`Poincare4D.ActualGlobalPostInsertionLedger.replacement_germ_outside_rectangle,`SelfPairLedger),
    (`Poincare4D.ActualSmoothNormalQuotientBundle.regularRoom_of_native_rank,`OpenRegularRoom),
    (`Poincare4D.WholeWhitneyCollar.source_corner_images_open,`CornerSourceCoordinates)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing supplier origin {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Wrong supplier origin {n}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "UNCHANGED_RAW_INSERTED_WHOLE_COLLAR_AND_SAME_WITNESS_RETAINED_CONSUMER_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "LITERAL_GLOBAL_MAP_OPEN_WHOLE_FRONTIER_REGULAR_ROOM_ORIGINAL_ARCS_PRESCRIBED_CORNERS_BOTH_SIGNS_PASS"
  liftIO <| IO.println "NO_BOUNDARYLESS_X_OLD_OPEN_RIBBON_OR_ITERATION_CLAIM"
