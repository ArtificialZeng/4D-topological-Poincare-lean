import RoundMarkerMain
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRoundMarkerPullbackGate
theorem actual_marker_target : ActualRoundMarkerPullback.roundMarkerPullbackTarget :=
  ActualRoundMarkerPullback.roundMarkerPullbackTarget_holds
end Poincare4D.ActualRoundMarkerPullbackGate
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`RoundMarkerTarget, `RoundMarkerCore, `RoundMarkerMain, `AuditRoundMarker]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditRoundMarker
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"

  let producers : Array Name := #[`Poincare4D.ActualRoundMarkerPullback.roundMarkerPullbackTarget_holds]
  let targets : Array Name := #[`Poincare4D.ActualRoundMarkerPullback.roundMarkerPullbackTarget]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst (targets[i]!) do throwError "Changed frozen raw"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe closure {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualRoundMarkerPullback.actual_parameter_inverse_base,
    `Poincare4D.ActualRoundMarkerPullback.actual_parameter_inverse_normal,
    `Poincare4D.ActualRoundMarkerPullback.actual_pointwise_physical,
    `Poincare4D.ActualRoundMarkerPullback.actualUnitDirection,
    `Poincare4D.ActualRoundMarkerPullback.actualSourceDirection,
    `Poincare4D.ActualRoundMarkerPullback.actual_unit_pullback,
    `Poincare4D.ActualRoundMarkerPullback.actual_source_marker_base,
    `Poincare4D.ActualRoundMarkerPullback.actual_source_marker_normal,
    `Poincare4D.ActualSameGNormalInverseComparison.actual_radial_reading,
    `Poincare4D.ActualContinuousNormalDiskRounding.radialRound_inverse,
    `Poincare4D.ActualContinuousNormalDiskRounding.radialRound_inverse_right,
    `Poincare4D.ActualContinuousNormalDiskRounding.radialRound_smul_nonneg,
    `Poincare4D.ActualSameGNormalDiskRounding.circle_normal_invertible,
    `Poincare4D.ActualSameGNormalDiskRounding.circle_normal_continuous,
    `Poincare4D.ActualContinuousNormalDiskRounding.joint_radialized]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println "ACTUAL_INVERSE_PARAMETER_POINTWISE_PHYSICAL_AND_DOUBLE_CONJUGATE_MARKER_NO_ZERO_CLAIM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
