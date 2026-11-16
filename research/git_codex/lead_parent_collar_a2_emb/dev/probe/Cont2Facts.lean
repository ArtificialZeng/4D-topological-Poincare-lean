import PCEMain
import PCEInterpolation
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count := 0
  for (n, ci) in env.constants.toList do
    let s := n.toString
    if ci.isTheorem && s.startsWith "Poincare4D." &&
      (s.contains "jLocal" || s.contains "collarRealR" || (s.contains "RevPC" && s.contains "core")) then
      if count < 35 then logInfo m!"{n}: {ci.type}"
      count := count + 1
