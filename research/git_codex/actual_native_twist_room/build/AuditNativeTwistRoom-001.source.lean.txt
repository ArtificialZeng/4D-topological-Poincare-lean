import OriginalMarkedComponents
import AuditNativeSphereRoom
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`AuditNativeSphereRoom, `NativeNormalFrame, `NativeSphereConsumer, `NativeSphereDifferential, `NativeSphereInverse, `NativeSphereRoom, `NativeTwistRoomTarget, `OriginalMarkedComponents, `OriginalMiddleBaseline, `OriginalProductBox, `OriginalSourceSide, `AuditNativeTwistRoom]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditNativeTwistRoom
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration: {n}"
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditNativeTwistRoom
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Axiom/unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}, {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert m (counts.getD m 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && m != `AuditNativeSphereRoom && m != `AuditNativeTwistRoom then throwError "Unaudited module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,c) in #[
    (`Poincare4D.ActualNativeTwistRoom.exact_original_sphere_room_consumer,`Poincare4D.ActualNativeTwistRoom.original_sphere_room),
    (`Poincare4D.ActualNativeTwistRoom.original_lower_field_agrees,`Poincare4D.ActualLowerWhitneyRepresentative.actualLowerWhitneyRepresentativeTarget_holds),
    (`Poincare4D.ActualNativeTwistRoom.sphere_room_of_curve,`Poincare4D.ActualNativeTwistRoom.exists_sphere_inverse),
    (`Poincare4D.ActualNativeTwistRoom.exists_sphere_inverse,`Poincare4D.ActualTransverseSphereCornerChart.exists_smooth_ift_chart),
    (`Poincare4D.ActualNativeTwistRoom.actualSphereRoomTarget_holds,`Poincare4D.ActualLowerWhitneyRepresentative.same_original_left_gamma_regular),
    (`Poincare4D.ActualNativeTwistRoom.original_middle_baseline,`Poincare4D.OpenEqOnWhitneyCollar.OpenWholeCollar.lower_middle)] do
    let some (.thmInfo info) := env.find? n | throwError "Missing theorem {n}"
    unless info.value.getUsedConstants.contains c do throwError "Missing actual producer {n}, {c}"
  for (n,c) in #[
    (`Poincare4D.ActualNativeTwistRoom.original_marked_components,`Poincare4D.ActualNativeTwistRoom.original_middle_baseline),
    (`Poincare4D.ActualNativeTwistRoom.original_marked_components,`Poincare4D.ActualNativeTwistRoom.actual_original_source_side),
    (`Poincare4D.ActualNativeTwistRoom.original_marked_components,`Poincare4D.ActualNativeTwistRoom.original_normal_product_box),
    (`Poincare4D.ActualNativeTwistRoom.original_marked_components,`Poincare4D.ActualNativeTwistRoom.normalFrame),
    (`Poincare4D.ActualNativeTwistRoom.original_sheet_formula,`Poincare4D.ActualNativeTwistRoom.normalPoint_eq)] do
    let some (.thmInfo info) := env.find? n | throwError "Missing actual component {n}"
    unless info.value.getUsedConstants.contains c do throwError "Missing actual component edge {n}, {c}"
  for (n,m) in #[
    (`Poincare4D.ActualTransverseSphereCornerChart.exists_smooth_ift_chart,`ActualTransverseCornerChart),
    (`Poincare4D.CanonicalSphereArcNormal.sphereVariation_smooth,`SphereNormalVariation),
    (`Poincare4D.ActualLowerWhitneyRepresentative.same_original_left_gamma_regular,`SameOriginalGamma)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing supplier {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Supplier shadowed {n}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "ACTUAL_SPHERE_ROOM_SMOOTH_INVERSE_CANONICAL_INTERVAL_FIELD_STD3_SAFETY_PASS"
  liftIO <| IO.println "ORIGINAL_MIDDLE_BASELINE_RAW_PRODUCER_PASS"
  liftIO <| IO.println "FULL_FOUR_DIMENSIONAL_ORIGINAL_NATIVE_ROOM_NOT_CLAIMED"
  liftIO <| IO.println "ALL_OWNED_NATIVE_ROOM_PARTIAL_PACKET_STD3_SAFETY_PASS"
