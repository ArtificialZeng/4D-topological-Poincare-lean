import RequestBridgeTarget
import OneChunkTarget
import H2R5Target
import H2R5Reindex
import Lean

namespace ClosureSweep
open Lean Elab Command

/-- Follow every type and theorem/definition/opaque value, including generated auxiliaries. -/
def checkRoots (roots : Array Name) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let moduleNames := env.header.moduleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut cache : Std.HashMap Name (Array Name) := {}
  let mut failures : Nat := 0
  for root in roots do
    let mut queue := #[root]
    let mut scheduled := ({} : Std.HashSet Name).insert root
    let mut parents : Std.HashMap Name Name := {}
    let mut unknown : Array Json := #[]
    let mut index := 0
    while index < queue.size do
      let name := queue[index]!
      index := index + 1
      let some info := env.find? name | do
        let mut path := #[name]
        let mut cursor := name
        while let some parent := parents[cursor]? do
          path := path.push parent
          cursor := parent
        let referringModule := parents[name]?.bind fun parent =>
          (env.getModuleIdxFor? parent).map fun idx => moduleNames[idx.toNat]!.toString
        unknown := unknown.push <| Json.mkObj [
          ("name", toJson name.toString),
          ("referring_module", toJson referringModule),
          ("path", toJson (path.reverse.map Name.toString))]
        continue
      let deps ← match cache[name]? with
        | some deps => pure deps
        | none => do
          let deps := info.getUsedConstantsAsSet.toArray
          cache := cache.insert name deps
          pure deps
      for dep in deps do
        if !scheduled.contains dep then
          scheduled := scheduled.insert dep
          parents := parents.insert dep name
          queue := queue.push dep
    let (axioms, axiomsOK) ← try
        let names ← collectAxioms root
        pure (Json.mkObj [("names", toJson (names.map Name.toString))], names.all allowed.contains)
      catch ex => pure (Json.mkObj [("error", toJson (← ex.toMessageData.toString))], false)
    let passed := unknown.isEmpty && axiomsOK
    if !passed then failures := failures + 1
    let owner := (env.getModuleIdxFor? root).map fun idx => moduleNames[idx.toNat]!.toString
    IO.println <| (Json.mkObj [
      ("root", toJson root.toString), ("owner_module", toJson owner),
      ("constants_visited", toJson scheduled.size),
      ("unknown", toJson unknown), ("collectAxioms", axioms),
      ("status", toJson (if passed then "PASS" else "FAIL"))]).compress
    (← IO.getStdout).flush
  if failures > 0 then throwError "Closure sweep failed for {failures} roots"

end ClosureSweep

run_cmd ClosureSweep.checkRoots #[
  `Poincare4D.Section10H6.chunkTrajectoryBridgeTarget,
  `Poincare4D.H2R5.h2TargetR3_of_h2TargetR5
]

-- Environment-wide dangling-reference scan (pattern of the H2 author probe 042-P7); throws on any reference to an unknown constant.
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut bad : Array (Name × Name) := #[]
  let mut n : Nat := 0
  for (c,ci) in env.constants.toList do
    n := n + 1
    for u in ci.getUsedConstantsAsSet.toArray do
      if (env.find? u).isNone then bad := bad.push (c,u)
  let missing := (bad.map (·.2)).toList.eraseDups
  let mods := ((bad.map (·.1)).toList.map fun c => match env.getModuleIdxFor? c with
    | some i => env.header.moduleNames[i.toNat]! | none => `main).eraseDups
  IO.println s!"DANGLING constants_scanned={n} references={bad.size} distinct_missing={missing.length} {missing.take 20} referrer_modules={mods}"
  if bad.size > 0 then throwError m!"dangling references: {bad.size}"
