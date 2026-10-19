import Lean
open Lean

def main (args : List String) : IO Unit := do
  let some path := args.head? | throw (IO.userError "need input.tsv")
  let input ← IO.FS.readFile path
  for line in input.splitOn "\n" do
    if line.isEmpty then continue
    let fields := line.splitOn "\t"
    if fields.length != 3 then throw (IO.userError "bad TSV")
    let m := fields[0]!
    let src := fields[1]!
    let obj := fields[2]!
    if src != "-" then
      let txt ← IO.FS.readFile src
      let (h, _, msgs) ← Lean.Parser.parseHeader (Lean.Parser.mkInputContext txt src)
      if msgs.hasErrors then throw (IO.userError s!"parse errors: {m}")
      for i in Lean.Elab.HeaderSyntax.imports h do
        IO.println s!"SOURCE\t{m}\t{i.module}\t{i.isMeta}\t{i.isExported}\t{i.importAll}"
    let (d, _reg) ← Lean.readModuleData obj
    IO.println s!"MODULE\t{m}\t{d.imports.size}"
    for i in d.imports do
      IO.println s!"NATIVE\t{m}\t{i.module}\t{i.isMeta}\t{i.isExported}\t{i.importAll}"
