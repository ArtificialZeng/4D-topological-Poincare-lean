import R10FSphereTargetR42
import Lean
open Lean Elab Command
run_cmd do
  let env := (← getEnv).setExporting false
  for (n, _) in env.constants do
    let s := n.toString
    if s.startsWith "OnePoint." &&
      ["isOpen", "isClosed", "coe", "rec"].any (fun k => s.contains k) && s.length < 52 then
      if !s.contains "proof" then logInfo m!"{n}"
