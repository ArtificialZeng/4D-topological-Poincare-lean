import OriginalDiskSourceTarget
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  IO.FS.writeFile "/tmp/closure_OriginalDiskSourceTarget.txt" (String.intercalate "\n" (env.header.moduleNames.toList.map toString))
