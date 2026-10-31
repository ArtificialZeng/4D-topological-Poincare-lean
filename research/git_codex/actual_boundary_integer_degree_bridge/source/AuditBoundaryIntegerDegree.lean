import BoundaryIntegerDegreeMain
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryIntegerDegreeGate
theorem actual_turn : ActualBoundaryIntegerDegreeBridge.turnWindingNativeTarget :=
  ActualBoundaryIntegerDegreeBridge.actual_turn_winding_native
theorem actual_boundary : ActualBoundaryIntegerDegreeBridge.boundaryWindingIntegerTarget :=
  ActualBoundaryIntegerDegreeBridge.actual_boundary_winding_integer
theorem actual_index : ActualBoundaryIntegerDegreeBridge.normalIndexIntegerTarget :=
  ActualBoundaryIntegerDegreeBridge.actual_normal_index_integer
end Poincare4D.ActualBoundaryIntegerDegreeGate
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`BoundaryIntegerDegreeTarget, `BoundaryIntegerDegreeCore, `BoundaryIntegerDegreeMain, `AuditBoundaryIntegerDegree]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditBoundaryIntegerDegree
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

  let producers : Array Name := #[`Poincare4D.ActualBoundaryIntegerDegreeBridge.actual_turn_winding_native, `Poincare4D.ActualBoundaryIntegerDegreeBridge.actual_boundary_winding_integer, `Poincare4D.ActualBoundaryIntegerDegreeBridge.actual_normal_index_integer]
  let targets : Array Name := #[`Poincare4D.ActualBoundaryIntegerDegreeBridge.turnWindingNativeTarget, `Poincare4D.ActualBoundaryIntegerDegreeBridge.boundaryWindingIntegerTarget, `Poincare4D.ActualBoundaryIntegerDegreeBridge.normalIndexIntegerTarget]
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
    `Poincare4D.ActualBoundaryIntegerDegreeBridge.turnWindingNativeTarget_holds,
    `Poincare4D.ActualBoundaryIntegerDegreeBridge.boundary_angle_eq_phaseTurns,
    `Poincare4D.ActualBoundaryIntegerDegreeBridge.mapped_base_loop,
    `Poincare4D.ActualBoundaryIntegerDegreeBridge.boundaryWindingIntegerTarget_holds,
    `Poincare4D.ActualBoundaryIntegerDegreeBridge.normalIndexIntegerTarget_holds,
    `Poincare4D.ActualIntegerFramingObstruction.turnLift_lifts,
    `Poincare4D.ActualIntegerFramingObstruction.turnWinding_endpoint,
    `AddCircle.windingNumber_eq_div,
    `Poincare4D.ComplexBoundaryDegree.boundaryAngle_apply,
    `Poincare4D.FramingInvariant.baseCircleLoop_apply,
    `Poincare4D.CircleDegreeWinding.normalIndex_eq_boundaryWinding]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println "ACTUAL_ORIGINAL_BOUNDARY_PHASE_AND_LIFT_INTEGER_EQUALS_NATIVE_DEGREE_NO_ZERO_OR_FIELD_EXISTENCE"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
