import H345MasterR4
/-! Probe (no receipt). Reads dev/master_stmt.tsv (statement closure of the master frame).
For every closure constant c from a NON-library frame module, lists the closure constants d from
the staged October library (module root `Poincare4D`, excluding `Poincare4D.Freedman.Proper`)
that c references DIRECTLY (type, def body, ctor field types). Writes dev/frame_to_lib.tsv. -/
open Lean Elab Command

def RAUr.isStaged (m : Name) : Bool :=
  m.getRoot == `Poincare4D && !((`Poincare4D.Freedman.Proper).isPrefixOf m)

run_cmd do
  let env ← getEnv
  let txt ← IO.FS.readFile "../master_stmt.tsv"
  let rows := (txt.splitOn "\n").filter (· ≠ "")
  let mut cl : NameSet := {}
  for r in rows do
    let f := r.splitOn "\t"
    cl := cl.insert f[1]!.toName
  let mut out : Array String := #[]
  for r in rows do
    let f := r.splitOn "\t"
    let n := f[1]!.toName
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    if RAUr.isStaged m || m.getRoot == `Poincare4D then continue
    let some ci := env.find? n | continue
    let v : Array Name := match ci with
      | .defnInfo d => d.value.getUsedConstants
      | _ => #[]
    let used := ci.type.getUsedConstants ++ v
    let mut seen : NameSet := {}
    for d in used do
      if seen.contains d || !cl.contains d then continue
      seen := seen.insert d
      let some j := env.getModuleIdxFor? d | continue
      let md := env.header.moduleNames[j.toNat]!
      if RAUr.isStaged md then
        out := out.push s!"{n}\t{m}\t{d}\t{md}"
  IO.FS.writeFile "../frame_to_lib.tsv" (String.intercalate "\n" out.toList ++ "\n")
  logInfo m!"edges frame->staged library: {out.size}"
