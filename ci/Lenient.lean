import Lean
/-! Discovery only: elaborate a file, print every message, and write the .olean even if there were
errors (failed proofs become `sorryAx`). Never used for the submission itself. -/
open Lean Elab
unsafe def main (args : List String) : IO UInt32 := do
  let file :: mod :: olean :: _ := args | throw <| IO.userError "usage: FILE MODULE OLEAN"
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let input ← IO.FS.readFile file
  let ictx := Parser.mkInputContext input file
  let (header, ps, msgs) ← Parser.parseHeader ictx
  let opts : Options := (({} : Options).set `autoImplicit false).set `pp.unicode.fun true
  -- The kernel is skipped here: a slow file would hold up everything that imports it. ci/ci.sh checks it separately.
  let opts := if (← IO.getEnv "KERNEL") == some "1" then opts else opts.set `debug.skipKernelTC true
  let (env, msgs) ← processHeader header opts msgs ictx (trustLevel := 1024) (mainModule := mod.toName)
  if msgs.hasErrors then
    for m in msgs.toList do IO.print (← m.toString)
    return 2
  let s ← IO.processCommands ictx ps (Command.mkState env msgs opts)
  let mut n := 0
  for m in s.commandState.messages.toList do
    if m.severity == .error then
      n := n + 1
      IO.println "@@ERR"; IO.print (← m.toString)
  let some dir := (System.FilePath.mk olean).parent | return 3
  IO.FS.createDirAll dir
  writeModule s.commandState.env olean
  IO.println s!"@@DONE {n}"
  return 0
