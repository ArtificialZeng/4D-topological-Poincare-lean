import Lean

open Lean in
def main (args : List String) : IO Unit := do
  initSearchPath ⟨args[1]!⟩
  let mut pending : Array Name := #[`ActualMeridianDetector, `StageNegativeCorner]
  let mut visited : Std.HashSet Name := {}
  let aliasDir := args.headD ""
  while !pending.isEmpty do
    let k := pending.back!
    pending := pending.pop
    unless visited.contains k do
      visited := visited.insert k
      let path ← findOLean k
      if path.toString.startsWith aliasDir then
        let (data,_) ← readModuleData path
        IO.println s!"{k} {path}"
        for d in data.imports do
          pending := pending.push d.module
