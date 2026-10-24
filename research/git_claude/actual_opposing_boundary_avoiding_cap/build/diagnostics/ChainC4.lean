import FixedCurveCapCore
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let names := env.header.moduleNames
  let mut idx : Std.HashMap Name Nat := {}
  for i in [0:names.size] do idx := idx.insert names[i]! i
  for target in [`Poincare4D.Freedman.Proper.ProperCoreExtension] do
    -- BFS from OppBoundary
    let mut parent : Std.HashMap Name Name := {}
    let mut queue : Array Name := #[`FixedCurveCapCore]
    let mut seen : Std.HashSet Name := {}
    seen := seen.insert `FixedCurveCapCore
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
    while cur != `FixedCurveCapCore do
      match parent.get? cur with
      | some p => chain := p :: chain; cur := p
      | none => cur := `FixedCurveCapCore
    IO.println s!"{target}: {chain}"
