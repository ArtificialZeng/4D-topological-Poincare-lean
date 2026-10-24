import NativeInteriorCharts
import CappedBoundary
import CappedEndTransfer
import ActualWPackage
import ActualNativeClusterComparisons
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mods : Array Name := #[`NativeInteriorCharts, `CappedBoundary, `CappedEndTransfer, `ActualWPackage, `ActualNativeClusterComparisons]
  let mut out : Array String := #[]
  for (n, ci) in env.constants.toList do
    match env.getModuleIdxFor? n with
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      if mods.contains m then
        let v := match ci.value? with | some e => toString e.hash | none => "-"
        out := out.push s!"{m}\t{n}\t{ci.type.hash}\t{v}"
    | none => pure ()
  IO.FS.writeFile "/tmp/decls_mine.txt" (String.intercalate "\n" (out.qsort (· < ·)).toList)
