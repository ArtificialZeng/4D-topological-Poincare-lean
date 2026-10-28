import Lean
open Lean

def main (args : List String) : IO Unit := do
  let paths ← IO.FS.lines args.head!
  for f in paths do
    let (d,r) ← readModuleData f
    IO.println (Json.mkObj [("file",Json.str f),("imports",Json.arr (d.imports.map (fun i => Json.str i.module.toString)))]).compress
    let _ := r
