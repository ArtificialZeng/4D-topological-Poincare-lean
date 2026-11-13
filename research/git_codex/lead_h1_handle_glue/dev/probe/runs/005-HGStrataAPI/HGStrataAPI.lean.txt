import HGOldFrontier
import Lean
open Lean Elab Command in
run_cmd do
  for (n, _) in (← getEnv).constants.toList do
    let s := n.toString
    if s.startsWith "Poincare4D" &&
      ((s.contains "bottom" && s.contains "top") || s.endsWith "NeatFrontier") then
      logInfo m!"{n}"
