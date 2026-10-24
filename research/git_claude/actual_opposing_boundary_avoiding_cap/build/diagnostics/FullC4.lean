import FixedCurveCapCore
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mut out : Array String := #[]
  for (n, ci) in env.constants.toList do
    match env.getModuleIdxFor? n with
    | some idx =>
      if env.header.moduleNames[idx.toNat]! == `NativeInteriorCharts then
        let v := match ci.value? with | some e => toString e | none => "-"
        out := out.push s!"{n}\t{ci.levelParams}\t{toString ci.type}\t{v}"
    | none => pure ()
  IO.FS.writeFile "/tmp/aobc_full_c4.txt" (String.intercalate "\n" (out.qsort (· < ·)).toList)
