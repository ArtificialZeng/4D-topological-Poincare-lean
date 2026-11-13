import SBA5Assembly
import Lean
noncomputable section
namespace Poincare4D.SBA5.AuditTypes
open SBase ParentCollarLead SmoothStageLead
theorem stageBase_exact : A1 → A4 → pcollA2Target → pcollCornerSmoothTarget →
    pcollA3OutsideTarget → pcollA3JunctionTarget → pcollParentHalfTarget →
    AssemblyResidualTarget → stageBaseTarget := stageBase_of_leaves
end Poincare4D.SBA5.AuditTypes

open Lean Elab Command in
run_cmd do
  let root := "/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_stage_base_assembly"
  for manifest in #["GAP_FREEZE.sha256", "SOURCE_FREEZE.sha256"] do
    let r ← liftIO <| IO.Process.output {
      cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", manifest], cwd := some root }
    unless r.exitCode == 0 do throwError "FREEZE_FAILURE {manifest}: {r.stdout} {r.stderr}"
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`SBA5Transport, `SBA5Gluing, `SBA5AtlasTransport,
    `SBA5ChildInjectivity, `SBA5Injectivity, `SBA5Gap, `SBA5Assembly]
  let mut owned : Array Name := #[`Poincare4D.SBA5.AuditTypes.stageBase_exact]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let ns := env.header.moduleData[i]!.constNames
        if ns.isEmpty then throwError "EMPTY_OWNED_MODULE {m}"
        owned := owned ++ ns
    unless found do throwError "MISSING_OWNED_MODULE {m}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut theorems : Nat := 0
  for n in owned do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "DISALLOWED_OWNED_DECLARATION {n}"
    if ci.isTheorem then theorems := theorems + 1
    if ci.type == mkConst `Poincare4D.SBA5.AssemblyResidualTarget then
      throwError "UNEXPECTED_UNCONDITIONAL_GAP_INHABITANT {n}"
  let mut pending : Array Name := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "UNKNOWN_CONSTANT_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then
        throwError "DISALLOWED_CLOSURE_CONSTANT {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "NONSTANDARD_AXIOM {n}"
        axioms := axioms.push n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
      | _ => pure ()
  unless axioms.size == 3 do throwError "EXPECTED_STD3 found {axioms}"
  match env.find? `Poincare4D.SBA5.AssemblyResidualTarget with
  | some (.defnInfo v) => unless v.type.isProp do throwError "GAP_IS_NOT_PROP"
  | _ => throwError "GAP_IS_NOT_A_DEFINITION"
  let some ci := env.find? `Poincare4D.SBA5.stageBase_of_leaves |
    throwError "MISSING_FINAL_THEOREM"
  unless ci.isTheorem && ci.type.getUsedConstants.contains `Poincare4D.SBA5.AssemblyResidualTarget do
    throwError "FINAL_THEOREM_MUST_RETAIN_EXPLICIT_GAP"
  logInfo m!"AUDIT_PASS owned={owned.size} theorems={theorems} closure={seen.size} axioms={axioms}"
  logInfo "CONDITIONAL_ONLY: AssemblyResidualTarget is open; leaf-only A5 and original Poincare remain incomplete."
