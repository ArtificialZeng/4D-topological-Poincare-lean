import Lean

open Lean

-- Read actual object imports, including all module-system parts.
-- Keep compacted regions mapped for this bounded process; do not unmap live object data.
unsafe def objectImports (file : System.FilePath) : IO (Array String) := do
  let first ← readModuleData file
  let mut parts := #[first]
  if first.1.isModule then
    let server ← CompactedRegion.read (α := ModuleData)
      ⟨file.toString ++ ".server"⟩ #[first.2]
    let priv ← CompactedRegion.read (α := ModuleData)
      ⟨file.toString ++ ".private"⟩ #[first.2, server.2]
    parts := parts ++ #[server, priv]
  let mut names : Array String := #[]
  for part in parts do
    for imp in part.1.imports do
      let text := String.ofList imp.module.toString.toList
      if !names.contains text then names := names.push text
  return names

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← getBuildDir)
  let mut queue := args.toArray
  let mut seen : Std.HashSet String := {}
  let mut index := 0
  let mut failures := 0
  while index < queue.size do
    let mod := queue[index]!
    index := index + 1
    if seen.contains mod then continue
    seen := seen.insert mod
    try
      let file ← findOLean mod.toName
      let imports ← objectImports file
      IO.println <| Json.compress <| Json.mkObj [
        ("module", toJson mod), ("olean", toJson file.toString), ("imports", toJson imports)]
      queue := queue ++ imports
    catch ex =>
      failures := failures + 1
      IO.println <| Json.compress <| Json.mkObj [
        ("module", toJson mod), ("error", toJson ex.toString)]
  return if failures == 0 then 0 else 1
