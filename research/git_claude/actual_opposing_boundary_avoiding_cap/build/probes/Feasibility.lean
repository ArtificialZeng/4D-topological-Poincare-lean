import OppBoundary
import FixedCurveCapCore
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let roots : Array Name := #[`Poincare4D.ActualOriginalOpposingBoundaryCurve.opposingBoundaryCurveTarget_holds,
    `Poincare4D.ActualFixedCurveCapAvoidance.fixedCurveCapAvoidanceTarget_holds]
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := roots
  let mut missing : Array Name := #[]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      match env.find? n with
      | some ci =>
        let vals : Array Expr := match ci with
          | .thmInfo v => #[v.value] | .defnInfo v => #[v.value] | .opaqueInfo v => #[v.value] | _ => #[]
        for e in vals.push ci.type do
          for m in e.getUsedConstants do
            unless seen.contains m do stack := stack.push m
      | none => missing := missing.push n
  liftIO <| IO.println s!"CLOSURE {seen.size} MISSING {missing.size} {missing.toList.take 10}"
