import Lean
open Lean

def main (args : List String) : IO Unit := do
 let some path := args.head? | throw (IO.userError "need TSV")
 let input ← IO.FS.readFile path
 for line in input.splitOn "\n" do
  if line.isEmpty then continue
  let f := line.splitOn "\t"
  if f.length != 4 then throw (IO.userError "bad TSV")
  let txt ← IO.FS.readFile f[1]!
  let (h,_,msgs) ← Lean.Parser.parseHeader (Lean.Parser.mkInputContext txt f[1]!)
  if msgs.hasErrors then throw (IO.userError "header parse failure")
  let (a,_ra) ← Lean.readModuleData f[2]!
  let (b,_rb) ← Lean.readModuleData f[3]!
  IO.println s!"MODE\t{f[0]!}\t{Lean.Elab.HeaderSyntax.isModule h}\t{a.isModule}\t{b.isModule}"
