import UnitCircleAngularMain
import CapPairingCompletionCharts
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCircleAngularClockGate
theorem actual_raw : ActualUnitCircleAngularClock.unitCircleAngularClockTarget :=
  ActualUnitCircleAngularClock.actual_unit_circle_angular_clock
end Poincare4D.ActualUnitCircleAngularClockGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`UnitCircleAngularTarget,`UnitCircleAngularCore,
    `UnitCircleAngularMain,`AuditUnitCircleAngular]
  let mut count := 0
  let mut priv := 0
  let mut generated := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditUnitCircleAngular
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard owned axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then generated := generated+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"
  let producer := `Poincare4D.ActualUnitCircleAngularClock.unitCircleAngularClockTarget_holds
  let raw := `Poincare4D.ActualUnitCircleAngularClock.unitCircleAngularClockTarget
  let literal := `Poincare4D.ActualUnitCircleAngularClock.actual_unit_circle_angular_clock_literal
  let some ci := env.find? producer | throwError "Missing actual producer"
  unless ci.type == mkConst raw do throwError "Changed exact frozen raw"
  let some li := env.find? literal | throwError "Missing literal consumer"
  let some (.defnInfo ri) := env.find? raw | throwError "Missing raw definition"
  unless (←liftTermElabM <| Meta.isDefEq li.type ri.value) do throwError "Changed literal raw type"
  liftIO <| IO.println s!"SUPPLIED {producer} {raw}"
  liftIO <| IO.println s!"LITERAL {literal} {raw}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := #[producer,literal]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some info := env.find? n | throwError "Unknown closure constant {n}"
      if info.isUnsafe then throwError "Unsafe actual closure {n}"
      let vals : Array Expr := match info with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push info.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualUnitCircleAngularClock.bottom_formula,
    `Poincare4D.ActualUnitCircleAngularClock.bottom_zero,
    `Poincare4D.ActualUnitCircleAngularClock.bottom_one,
    `Poincare4D.ActualUnitCircleAngularClock.bottom_from_start,
    `Poincare4D.ActualUnitCircleAngularClock.clock_phase,
    `Poincare4D.ActualUnitCircleAngularClock.clock_zero,
    `Poincare4D.ActualUnitCircleAngularClock.clock_one,
    `Poincare4D.ActualUnitCircleAngularClock.clock_scaled,
    `Poincare4D.ActualUnitCircleAngularClock.clock_early,
    `Poincare4D.ActualUnitCircleAngularClock.clock_late,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.bottomTheta,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.bottomSource,
    `Poincare4D.ActualUnitPolarTwistPatch.unitSource,
    `Poincare4D.ActualUnitPolarTwistPatch.UnitPolarTwistData.positive,
    `Poincare4D.ActualUnitPolarTwistPatch.UnitPolarTwistData.below_quarter,
    `Poincare4D.ActualIntegerFramingObstruction.circleParameter_coe,
    `AddCircle.homeomorphCircle_apply,`AddCircle.toCircle_apply_mk,
    `Circle.exp_injOn_Ioc,`Circle.exp_add,`Circle.coe_exp,`Circle.exp_two_pi,
    `Set.projIcc_of_mem]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println "ACTUAL_SAME_L_POSITIVE_CIRCLE_CLOCK_EARLY_CLAMP_LATE_STRICT_BOTTOM_EXCLUSION_T1_WRAP_NO_GLOBAL_LOG_NO_ZERO_INTEGER"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {generated} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
