import B2SLiteralLocalBirth
import B2SStatements
import Lean

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let entries ← env.header.moduleNames.mapM fun name => do
    let file ← liftIO <| findOLean name
    pure <| Json.arr #[toJson name.toString, toJson file.toString]
  liftIO <| IO.FS.writeFile "dev/probe/objs/Trading-imports.json" (Json.arr entries).compress
  logInfo m!"Trading imports: {entries.size}"
