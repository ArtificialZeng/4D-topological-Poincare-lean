import OriginalDiskIncidenceTarget
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  IO.FS.writeFile "/tmp/closure_OriginalDiskIncidenceTarget.txt" (String.intercalate "\n" (env.header.moduleNames.toList.map toString))
