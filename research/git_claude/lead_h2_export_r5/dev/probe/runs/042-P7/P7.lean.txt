import RequestBridgeTarget
import OneChunkTarget
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut bad : Array (Name × Name) := #[]
  for (n,ci) in env.constants.toList do
    let used := ci.type.getUsedConstants ++
      (match ci.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[])
    for u in used do
      if (env.find? u).isNone then bad := bad.push (n,u)
  logInfo m!"{bad.size} dangling references; first: {bad.extract 0 12}"
  let missing := (bad.map (·.2)).toList.eraseDups
  logInfo m!"distinct missing: {missing.length}: {missing.take 20}"
  let refs := (bad.map (·.1)).toList.eraseDups
  let mods := refs.map (fun n => match env.getModuleIdxFor? n with | some i => env.header.moduleNames[i.toNat]! | none => `main)
  logInfo m!"referrer modules: {mods.eraseDups}"
