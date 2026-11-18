import B7RetainedRoot
import Lean
open Lean Elab Command
run_cmd do
  for (n,d) in (← getEnv).constants.toList do
    if n.toString.endsWith "composeList_on" || n.toString.endsWith "rootRadii" then
      logInfo m!"{n} {repr n} {d.type}"
