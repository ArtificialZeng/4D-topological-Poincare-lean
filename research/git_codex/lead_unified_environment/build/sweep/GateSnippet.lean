import OriginalRealizationTerminal
import Lean

-- Add this after the gate's imports. Replace roots with the declarations being accepted.
-- The existing axiom and safety checks can follow this check.
open Lean in
run_cmd do
  let roots : Array Name := #[`Poincare4D.TopChainTerminal.originalRealizationTerminal_holds]
  let env := (← getEnv).setExporting false
  let mut cache : Std.HashMap Name (Array Name) := {}
  for root in roots do
    let mut queue := #[root]
    let mut scheduled := ({} : Std.HashSet Name).insert root
    let mut index := 0
    while index < queue.size do
      let name := queue[index]!
      index := index + 1
      let some info := env.find? name |
        throwError "Unknown constant {name} in the transitive closure of {root}"
      let deps ← match cache[name]? with
        | some deps => pure deps
        | none => do
          let deps := info.getUsedConstantsAsSet.toArray
          cache := cache.insert name deps
          pure deps
      for dep in deps do
        if !scheduled.contains dep then
          scheduled := scheduled.insert dep
          queue := queue.push dep
    Lean.logInfo m!"CONSTANT_CLOSURE_PASS {root}, constants={scheduled.size}"
