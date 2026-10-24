import FixedCurveCapCore
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  IO.FS.writeFile "/tmp/closure_c4.txt" (String.intercalate "\n" (env.header.moduleNames.toList.map toString))
