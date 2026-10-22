import JointCollarConsumer
import RoundedCompressionTarget
import Lean
set_option autoImplicit false
set_option maxHeartbeats 600000
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`JointCollarTarget,`JointCollarScalar,`JointCollarGeometry,`JointCollarSeparation,`IncomingJointCollarCore,`JointCollarConsumer,`RoundedCompressionTarget,`JointCollarAudit]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut counts : NameMap Nat := {}
  let mut total := 0
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `JointCollarAudit
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard dependency {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration {n}"
      counts := counts.insert m ((counts.find? m).getD 0 + 1)
      total := total+1
      liftIO <| IO.println s!"OWNED\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for m in owned do
    liftIO <| IO.println s!"MODULE\t{m}\t{(counts.find? m).getD 0}"
  for n in #[`Poincare4D.ActualIncomingJointCollar.actualIncomingJointCollarTarget_holds,
      `Poincare4D.ActualIncomingJointCollar.incoming_joint_collar_expanded_raw_consumer] do
    unless env.contains n do throwError "Missing exact produced joint collar {n}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "ACTUAL_INCOMING_JOINT_COLLAR_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "SAME_IESET_IEFAMILY_IEMARKEDCHART_NATIVE_JOINT_FAMILY_RANK_AND_DISJOINT_COLLARS;ROUNDED_SPHERE_TARGET_UNPROVED"
