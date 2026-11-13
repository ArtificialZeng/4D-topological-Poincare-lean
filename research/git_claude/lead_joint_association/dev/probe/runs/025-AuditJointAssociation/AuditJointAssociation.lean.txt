import JointMeetingChecks
import JointAssociationSanity
import IdealTheorem81
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`JointAssociationTarget, `JointMeetingTarget,
    `JointMeetingChecks, `JointAssociationSanity]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut found : Array Name := #[]
  let mut roots : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    if modules.contains env.header.moduleNames[i]! then
      found := found.push env.header.moduleNames[i]!
      roots := roots ++ env.header.moduleData[i]!.constNames
  unless modules.all found.contains do throwError "Missing delivered module"
  roots := roots.push `Poincare4D.IdealHandleModel.idealTheorem81_holds
  let mut visited : Std.HashSet Name := {}
  let mut pending : List Name := roots.toList
  let mut axioms : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if !visited.contains n then
      visited := visited.insert n
      let some ci := env.find? n | throwError "UNKNOWN CONSTANT in root closure: {n}"
      if ci.isUnsafe || ci.isPartial ||
          (roots.contains n && (Lean.Compiler.getImplementedBy? env n).isSome) then
        throwError "Disallowed implementation in closure: {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Disallowed axiom in closure: {n}"
        axioms := axioms.push n
      let refs := ci.type.getUsedConstants ++
        (ci.value? true |>.map Expr.getUsedConstants |>.getD #[])
      for r in refs do
        if !visited.contains r then pending := r :: pending
  for short in #[`geometricAssociationProducerTarget, `jointAssociationMeetingProducerTarget] do
    let n := `Poincare4D.JointAssociation ++ short
    let some (.defnInfo _) := env.find? n | throwError "Open target is not a definition: {n}"
  let script := r#"from pathlib import Path
import hashlib
root = Path("/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_joint_association")
rows = (root / "TARGET_FREEZE.sha256").read_text().splitlines()
assert len(rows) == 2
for row in rows:
    expected, name = row.split("  ", 1)
    actual = hashlib.sha256((root / name).read_bytes()).hexdigest()
    if actual != expected:
        raise RuntimeError("Frozen source changed: " + name)
print("FREEZE_HASHES_OK")
"#
  let checked ← liftIO <| IO.Process.output {
    cmd := "python3"
    args := #["-c", script] }
  unless checked.exitCode == 0 do throwError "Freeze check failed: {checked.stderr}"
  logInfo m!"{checked.stdout.trimAscii.toString}"
  logInfo m!"ROOTS {roots.size}; CLOSURE {visited.size}; AXIOMS {axioms}"
  logInfo m!"EXPLICIT_UNKNOWN_CONSTANT_WALK_PASS; LEAN {Lean.versionString}"
