import OppBoundary
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let names := env.header.moduleNames
  let mut out : Array String := #[]
  for i in [0:names.size] do
    let md := env.header.moduleData[i]!
    let imps := md.imports.map (·.module)
    if imps.contains `CapPairingCompletionCharts || imps.contains `NativeInteriorCharts || imps.contains `CappedBoundary || imps.contains `CappedEndTransfer || imps.contains `ActualWPackage then
      out := out.push s!"{names[i]!} <- {imps.toList.filter (fun m => [`CapPairingCompletionCharts, `NativeInteriorCharts, `CappedBoundary, `CappedEndTransfer, `ActualWPackage].contains m)}"
  IO.FS.writeFile "/tmp/aobc_importers.txt" (String.intercalate "\n" out.toList)
  IO.println s!"{out.size}"
