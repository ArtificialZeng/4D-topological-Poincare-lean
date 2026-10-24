import OppBoundary
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let names := env.header.moduleNames
  let mut idx : Std.HashMap Name Nat := {}
  for i in [0:names.size] do idx := idx.insert names[i]! i
  for target in [`CapPairingCompletionCharts, `CappedBoundary, `CappedEndTransfer, `NativeInteriorCharts] do
    -- BFS from OppBoundary
    let mut parent : Std.HashMap Name Name := {}
    let mut queue : Array Name := #[`OppBoundary]
    let mut seen : Std.HashSet Name := {}
    seen := seen.insert `OppBoundary
    let mut qi := 0
    while qi < queue.size do
      let m := queue[qi]!
      qi := qi + 1
      match idx.get? m with
      | some i =>
        for imp in env.header.moduleData[i]!.imports do
          unless seen.contains imp.module do
            seen := seen.insert imp.module
            parent := parent.insert imp.module m
            queue := queue.push imp.module
      | none => pure ()
    let mut chain : List Name := [target]
    let mut cur := target
    while cur != `OppBoundary do
      match parent.get? cur with
      | some p => chain := p :: chain; cur := p
      | none => cur := `OppBoundary
    IO.println s!"{target}: {chain}"
