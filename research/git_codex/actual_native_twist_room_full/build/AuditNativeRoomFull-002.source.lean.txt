import FullRoomConsumer
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CanonicalLift, `FullRoomConsumer, `FullRoomTarget, `NativeChart, `NativeRoomAssembly, `OpenInclusions, `ProductChart, `VariableFrame, `AuditNativeRoomFull]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditNativeRoomFull
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration: {n}"
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditNativeRoomFull
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Axiom/unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}, {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert m (counts.getD m 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && m != `AuditNativeRoomFull then throwError "Unaudited module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,c) in #[
    (`Poincare4D.ActualNativeTwistRoomFull.exact_original_native_room_consumer,`Poincare4D.ActualNativeTwistRoomFull.actualNativeTwistRoomTarget_holds),
    (`Poincare4D.ActualNativeTwistRoomFull.exact_expanded_raw_consumer,`Poincare4D.ActualNativeTwistRoomFull.expandedNativeRoomTarget_holds),
    (`Poincare4D.ActualNativeTwistRoomFull.actualNativeTwistRoomTarget_holds,`Poincare4D.ActualNativeTwistRoomFull.native_room),
    (`Poincare4D.ActualNativeTwistRoomFull.native_room,`Poincare4D.ActualNativeTwistRoom.original_marked_components),
    (`Poincare4D.ActualNativeTwistRoomFull.native_room,`Poincare4D.ActualNativeTwistRoomFull.nativeChart_smooth),
    (`Poincare4D.ActualNativeTwistRoomFull.native_room,`Poincare4D.ActualNativeTwistRoomFull.nativeChart_inverse_smooth),
    (`Poincare4D.ActualNativeTwistRoomFull.native_room,`Poincare4D.ActualNativeTwistRoomFull.canonical_lift_from_sheet),
    (`Poincare4D.ActualNativeTwistRoomFull.canonical_lift_from_sheet,`Poincare4D.ActualNativeTwistRoom.SphereRoom.transverse),
    (`Poincare4D.ActualNativeTwistRoomFull.frameRead_is_inverse,`Poincare4D.ActualNativeTwistRoomFull.columns_frameRead)] do
    let some ci := env.find? n | throwError "Missing actual declaration {n}"
    let value ← match ci with
      | .thmInfo i => pure i.value
      | .defnInfo i => pure i.value
      | _ => throwError "Expected actual body {n}"
    unless value.getUsedConstants.contains c do throwError "Missing actual edge {n}, {c}"
  for (n,m) in #[
    (`Poincare4D.ActualNativeTwistRoom.actualNativeTwistRoomTarget,`NativeTwistRoomTarget),
    (`Poincare4D.ActualNativeTwistRoom.NativeRoom,`NativeTwistRoomTarget),
    (`Poincare4D.ActualNativeTwistRoom.original_marked_components,`OriginalMarkedComponents),
    (`Poincare4D.ActualNativeTwistRoom.normalFrame,`NativeNormalFrame)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing sealed supplier {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Sealed API shadowed {n}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "UNCHANGED_ORIGINAL_NATIVE_ROOM_TARGET_AND_EXPANDED_CONSUMER_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "ACTUAL_FOUR_TO_X_CHART_BOTH_MAPS_SMOOTH_CANONICAL_NATIVE_LIFT_PASS"
  liftIO <| IO.println "NO_BOUNDARYLESS_X_INSERTION_INTEGER_DET_OR_POINCARE_CLAIM"
