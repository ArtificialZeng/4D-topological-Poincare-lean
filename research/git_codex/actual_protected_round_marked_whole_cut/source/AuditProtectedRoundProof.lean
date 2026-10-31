import ProtectedRoundWholeCutMain
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualProtectedRoundMarkedWholeCutGate
theorem actual_round_target : ActualProtectedRoundMarkedWholeCut.protectedRoundMarkedWholeCutTarget :=
  ActualProtectedRoundMarkedWholeCut.protectedRoundMarkedWholeCutTarget_holds
end Poincare4D.ActualProtectedRoundMarkedWholeCutGate
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ProtectedRoundWholeCutCore, `ProtectedRoundWholeCutMain, `AuditProtectedRoundProof]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditProtectedRoundProof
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

  let producers : Array Name := #[
    `Poincare4D.ActualProtectedRoundMarkedWholeCut.protectedRoundMarkedWholeCutFactoryTarget_holds,
    `Poincare4D.ActualProtectedRoundMarkedWholeCut.protectedRoundMarkedWholeCutTarget_holds]
  let targets : Array Name := #[
    `Poincare4D.ActualProtectedRoundMarkedWholeCut.protectedRoundMarkedWholeCutFactoryTarget,
    `Poincare4D.ActualProtectedRoundMarkedWholeCut.protectedRoundMarkedWholeCutTarget]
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
    `Poincare4D.ActualProtectedRoundMarkedWholeCut.combined_joint_forward,
    `Poincare4D.ActualProtectedRoundMarkedWholeCut.combined_joint_inverse,
    `Poincare4D.ActualProtectedRoundMarkedWholeCut.gauge_maps_U,
    `Poincare4D.ActualProtectedRoundMarkedWholeCut.combined_outside,
    `Poincare4D.ActualProtectedRoundMarkedWholeCut.combined_cap_fixed,
    `Poincare4D.ActualProtectedRoundMarkedWholeCut.combined_g_fixed,
    `Poincare4D.ActualProtectedRoundMarkedWholeCut.combined_initial,
    `Poincare4D.ActualProtectedRoundMarkedWholeCut.normal_inverse_radial,
    `Poincare4D.ActualProtectedRoundMarkedWholeCut.inverseRoundParameter,
    `Poincare4D.ActualProtectedRoundMarkedWholeCut.inverseRoundParameter_snd,
    `Poincare4D.ActualProtectedRoundMarkedWholeCut.inverseRoundParameter_fst,
    `Poincare4D.ActualProtectedRoundMarkedWholeCut.range_of_parameter_homeomorph,
    `Poincare4D.ActualProtectedRoundMarkedWholeCut.protectedRoundMarkedWholeCutFactoryTarget_holds,
    `Poincare4D.ActualSameGMarkedRadialGauge.sameGMarkedRadialGaugeTarget_holds,
    `Poincare4D.ActualSameGInverseNormalDiskControl.inverseNormalDiskControlTarget_holds,
    `Poincare4D.ActualContinuousNormalDiskRounding.continuousNormalDiskRoundingTarget_holds,
    `Poincare4D.ActualSameGNormalDiskRounding.circle_normal_continuous,
    `Poincare4D.ActualSameGNormalDiskRounding.circle_normal_invertible,
    `Poincare4D.ActualSameGInverseNormalDiskControl.actual_normal_left_inverse]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println "ACTUAL_RCUT_HALF_PARAMETER_AND_EXPLICIT_ANGULAR_RESIDUAL"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
