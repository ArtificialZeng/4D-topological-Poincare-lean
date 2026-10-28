import OriginalNativeImmersionMain
import Lean

open Lean in
def oicpDumpClosure (roots : Array Name) (path : String) (modPath : String) : CoreM Unit := do
  let env ← getEnv
  IO.FS.writeFile modPath (String.intercalate "\n" (env.header.moduleNames.map toString).toList)
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := roots
  let mut out : Array String := #[]
  let mut missing : Array Name := #[]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      match env.find? n with
      | some ci =>
        let vals : Array Expr := match ci with
          | .thmInfo v => #[v.value] | .defnInfo v => #[v.value] | .opaqueInfo v => #[v.value] | _ => #[]
        let mod := match env.getModuleIdxFor? n with
          | some idx => toString env.header.moduleNames[idx.toNat]!
          | none => "<current>"
        let vh := match vals[0]? with | some e => toString e.hash | none => "-"
        out := out.push s!"{n}\t{mod}\t{ci.type.hash}\t{vh}"
        for e in vals.push ci.type do
          for m in e.getUsedConstants do
            unless seen.contains m do stack := stack.push m
      | none => missing := missing.push n
  IO.FS.writeFile path (String.intercalate "\n" (out.qsort (· < ·)).toList)
  IO.println s!"CLOSURE {seen.size} MISSING {missing.size} {missing.toList.take 10}"

open Lean Elab Command in
run_cmd do
  liftCoreM <| oicpDumpClosure #[`Poincare4D.ActualOriginalControlledImmersion.originalNativeControlledImmersionTarget_holds] "/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_immersion_cap_pair/diagnostics/environment-check/original/closure.tsv" "/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_immersion_cap_pair/diagnostics/environment-check/original/modules.txt"
