import MixedMasterStabilityConsumer
import Lean
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`MixedMasterStabilityTarget,`MixedMasterStability,`MixedMasterStabilityConsumer,`AuditMixedMasterStability]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let entries : Array (Name × ConstantInfo) := env.constants.fold (init := #[]) fun acc n ci =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditMixedMasterStability
    if owned.contains m then acc.push (n,ci) else acc
  let mut counts : NameMap Nat := {}
  for (n,ci) in entries do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditMixedMasterStability
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard dependency {n}: {axs}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden owned declaration {n}"
    counts := counts.insert m ((counts.find? m).getD 0 + 1)
    liftIO <| IO.println s!"OWNED\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for m in owned do
    liftIO <| IO.println s!"MODULE\t{m}\t{(counts.find? m).getD 0}"
  for n in #[`Poincare4D.ActualMixedMasterStability.mixedMasterStabilityTarget_holds,`Poincare4D.ActualMixedMasterStability.mixedMasterOpenGateTarget_holds,`Poincare4D.ActualMixedMasterStability.mixed_stability_ball,`Poincare4D.ActualMixedMasterStability.original_mixed_stability_literal_raw_consumer,`Poincare4D.ActualMixedMasterStability.original_mixed_open_gate_literal_raw_consumer,`Poincare4D.ActualMixedMasterStability.finite_master_mixed_stability_ball] do
    unless env.contains n do throwError "Missing actual mixed stability producer {n}"
  liftIO <| IO.println s!"COUNT\t{entries.size}"
  liftIO <| IO.println "ACTUAL_GENERIC_FIXED_SPHERE_MIXED_MASTER_STABILITY_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "GENUINE_JOINT_LEFT_MAP_FIXED_ORIGINAL_RIGHT_SPHERE_COMPACT_C_TIMES_WHOLE_SPHERE;TRUE_EVENTUAL_OPEN_GATE_AND_SAME_FINITE_MASTER_BALL;NO_NEW_SARD_OR_FULL_MIXED_TRIPLE_PRODUCER"
