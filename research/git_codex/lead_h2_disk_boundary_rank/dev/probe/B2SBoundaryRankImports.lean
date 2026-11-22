import B2SDiskReparam
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Lean

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let imports ← env.header.moduleNames.mapM fun name => do
    let file ← liftIO <| findOLean name
    pure <| Json.arr #[toJson name.toString, toJson file.toString]
  liftIO <| IO.FS.writeFile "objs/imports.json" (Json.arr imports).compress
  logInfo m!"Resolved {imports.size} imported modules"
