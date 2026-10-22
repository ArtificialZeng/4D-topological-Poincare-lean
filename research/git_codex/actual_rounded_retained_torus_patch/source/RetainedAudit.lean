import RetainedConsumer
import Lean
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`RetainedTorusTarget,`RetainedClock,`RetainedCoverage,`RetainedParametrizationTarget,`RetainedLocalChart,`RetainedPhaseTarget,`RetainedPhase,`RetainedMain,`RetainedConsumer,`RetainedAudit]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let entries : Array (Name × ConstantInfo) := env.constants.fold (init := #[]) fun acc n ci =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `RetainedAudit
    if owned.contains m then acc.push (n,ci) else acc
  let mut counts : NameMap Nat := {}
  for (n,ci) in entries do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `RetainedAudit
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard dependency {n}: {axs}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden owned declaration {n}"
    counts := counts.insert m ((counts.find? m).getD 0 + 1)
    liftIO <| IO.println s!"OWNED\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for m in owned do
    liftIO <| IO.println s!"MODULE\t{m}\t{(counts.find? m).getD 0}"
  for n in #[`Poincare4D.ActualRoundedRetainedTorus.originalRetainedTorusTarget_holds,`Poincare4D.ActualRoundedRetainedTorus.originalParametrizedPatchTarget_holds,`Poincare4D.ActualRoundedRetainedTorus.nativeCircleClockTarget_holds,`Poincare4D.ActualRoundedRetainedTorus.original_retained_torus_literal_raw_consumer,`Poincare4D.ActualRoundedRetainedTorus.original_parametrized_patch_literal_raw_consumer,`Poincare4D.ActualRoundedRetainedTorus.native_circle_clock_literal_raw_consumer] do
    unless env.contains n do throwError "Missing actual raw producer {n}"
  liftIO <| IO.println s!"COUNT\t{entries.size}"
  liftIO <| IO.println "ACTUAL_ROUNDED_RETAINED_TORUS_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "ORIGINAL_NATIVE_TORUS_RETENTION_AND_ENTIRE_SPHERE_CYLINDER_LOCAL_COORDINATES;ACTUAL_CIRCLE_CLOCK_LOCAL_INVERSE;NOT_TRANSVERSE_SURFACE_LEDGER_NOT_DUAL_NOT_DET"
