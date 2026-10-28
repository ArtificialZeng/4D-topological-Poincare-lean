import Lean
open Lean

def main (args : List String) : IO Unit := do
  for f in args do
    let (d,r) ← readModuleData f
    IO.println s!"{f}\t{d.imports.map (fun i => i.module)}"
    let _ := r
