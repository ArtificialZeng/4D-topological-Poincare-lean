import CurrentMarkerIntegerMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCurrentMarkerIntegerGate
theorem actual_current_marker : ActualCurrentMarkerInteger.currentMarkerIntegerTarget :=
  ActualCurrentMarkerInteger.currentMarkerIntegerTarget_holds
end Poincare4D.ActualCurrentMarkerIntegerGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CurrentMarkerIntegerTarget, `CurrentMarkerIntegerCore,
    `CurrentMarkerIntegerMain, `AuditCurrentMarkerInteger]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditCurrentMarkerInteger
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
  let producer := `Poincare4D.ActualCurrentMarkerInteger.currentMarkerIntegerTarget_holds
  let target := `Poincare4D.ActualCurrentMarkerInteger.currentMarkerIntegerTarget
  let some ci := env.find? producer | throwError "Missing actual producer"
  unless ci.type == mkConst target do throwError "Changed exact frozen raw"
  liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[producer]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe closure constant {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualCurrentMarkerInteger.actualSourceLoop,
    `Poincare4D.ActualCurrentMarkerInteger.sourceLoop_literal_reflected,
    `Poincare4D.ActualCurrentMarkerInteger.sourceLoop_integerWinding,
    `Poincare4D.ActualCurrentMarkerInteger.sourceLoop_value,
    `Poincare4D.ActualCurrentMarkerInteger.currentMarkerInteger_of_actual,
    `Poincare4D.ActualRoundMarkerPullback.RoundMarkerPullbackData.source_direction,
    `Poincare4D.ActualRoundMarkerPullback.RoundMarkerPullbackData.source_direction_value,
    `Poincare4D.ActualRoundMarkerPullback.RoundMarkerPullbackData.direction_value,
    `Poincare4D.ActualReflectedLoopInteger.reflectedNormalizedLoop,
    `Poincare4D.ActualReflectedLoopInteger.integerWinding_reflected,
    `Poincare4D.ActualReflectedLoopInteger.loopData_value_eq_integerWinding,
    `Poincare4D.ActualIntegerFramingObstruction.integerLoopTarget_holds,
    `Poincare4D.ActualIntegerFramingObstruction.IntegerLoopData.lift_independent,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.NormalizedMarkedComparison.integer,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.NormalizedMarkedComparison.extension_iff,
    `Poincare4D.ActualRoundMarkerPullback.conjugateCircle]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed actual supplier {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
