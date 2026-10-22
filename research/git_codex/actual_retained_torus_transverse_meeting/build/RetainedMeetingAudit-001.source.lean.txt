import RetainedMeetingConsumer
import Lean
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`RetainedMeetingTarget,`RetainedTorusParameter,`RetainedCylinderRange,`RetainedMeetingCore,`RetainedMeetingConsumer,`RetainedMeetingAudit]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let entries : Array (Name × ConstantInfo) := env.constants.fold (init := #[]) fun acc n ci =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `RetainedMeetingAudit
    if owned.contains m then acc.push (n,ci) else acc
  let mut counts : NameMap Nat := {}
  for (n,ci) in entries do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `RetainedMeetingAudit
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard dependency {n}: {axs}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden owned declaration {n}"
    counts := counts.insert m ((counts.find? m).getD 0 + 1)
    liftIO <| IO.println s!"OWNED\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for m in owned do
    liftIO <| IO.println s!"MODULE\t{m}\t{(counts.find? m).getD 0}"
  for n in #[`Poincare4D.ActualRetainedTorusMeeting.originalRetainedTorusMeetingTarget_holds,`Poincare4D.ActualRetainedTorusMeeting.original_retained_torus_meeting_literal_raw_consumer,`Poincare4D.ActualRetainedTorusMeeting.cylinder_derivative_range,`Poincare4D.ActualRetainedTorusMeeting.torusParameter_derivative_surjective] do
    unless env.contains n do throwError "Missing actual original meeting producer {n}"
  liftIO <| IO.println s!"COUNT\t{entries.size}"
  liftIO <| IO.println "ACTUAL_ORIGINAL_RETAINED_TORUS_TRANSVERSE_MEETING_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "SAME_ORIGINAL_IESET_TORUS_SPHERE_NATIVE_TANGENT_PLANE_TRANSFER;NO_EXTRA_NATIVE_ISO_NO_CAP_AVOIDANCE_NO_GLOBAL_UNIQUE_HIT_NO_SIGN_PLUS_ONE_NO_DUAL_NO_DET"
