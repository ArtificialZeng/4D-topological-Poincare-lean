import SBA5AssemblyR2
import Lean
noncomputable section
namespace Poincare4D.SBA5.AuditTypesR2
open SBase ParentCollarLead SmoothStageLead
theorem base_exact : A1 → ∀ T m, Nonempty (StageBase T m) := stageBaseData_of_A1R2
theorem assembly_exact : A1 → A4 → pcollA2TargetR2 → pcollCornerSmoothTarget →
    pcollA3OutsideTarget → pcollA3JunctionTargetR2 → pcollParentHalfTargetR2 →
    R2.CollarResidualTargetR2 → stageBaseTarget := stageBase_of_leavesR2
end Poincare4D.SBA5.AuditTypesR2

open Lean Elab Command in
run_cmd do
  let root := "/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_stage_base_assembly"
  for manifest in #["GAP_FREEZE.sha256", "SOURCE_FREEZE.sha256", "GAP_R2_FREEZE.sha256",
      "SOURCE_R2_FREEZE.sha256", "INPUTS_R2_FREEZE.sha256"] do
    let r ← liftIO <| IO.Process.output {
      cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", manifest], cwd := some root }
    unless r.exitCode == 0 do throwError "FREEZE_FAILURE {manifest}: {r.stdout} {r.stderr}"
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`SBA5Transport, `SBA5Gluing, `SBA5AtlasTransport,
    `SBA5ChildInjectivity, `SBA5Injectivity, `SBA5BaseR2, `SBA5TransportR2,
    `SBA5ChildChartsR2, `SBA5IncidenceR2, `SBA5OpenSeamsR2, `SBA5AvoidanceR2,
    `SBA5BoundaryR2, `SBA5TopologyR2, `SBA5GapR2, `SBA5AssemblyR2]
  let mut owned : Array Name := #[`Poincare4D.SBA5.AuditTypesR2.base_exact,
    `Poincare4D.SBA5.AuditTypesR2.assembly_exact]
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
  let forbiddenR1 : Array Name := #[`Poincare4D.ParentCollarLead.ParentCollar,
    `Poincare4D.ParentCollarLead.pcollA2Target,
    `Poincare4D.ParentCollarLead.pcollA3JunctionTarget,
    `Poincare4D.ParentCollarLead.pcollParentHalfTarget,
    `Poincare4D.SBA5.AssemblyResidualTarget, `Poincare4D.SBA5.stageBase_of_leaves,
    `Poincare4D.SBA5.smoothStage_of_leaves]
  let gap := `Poincare4D.SBA5.R2.CollarResidualTargetR2
  let mut theorems : Nat := 0
  for n in owned do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "DISALLOWED_OWNED_DECLARATION {n}"
    if ci.isTheorem then theorems := theorems + 1
    if ci.type == mkConst gap then throwError "UNEXPECTED_UNCONDITIONAL_GAP_INHABITANT {n}"
  let walk (roots : Array Name) (rejectR1 : Bool) : CommandElabM (Nat × Array Name) := do
    let mut pending := roots
    let mut seen : Std.HashSet Name := {}
    let mut axioms : Array Name := #[]
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      unless seen.contains n do
        seen := seen.insert n
        let some ci := env.find? n | throwError "UNKNOWN_CONSTANT_IN_CLOSURE {n}"
        if rejectR1 && forbiddenR1.contains n then throwError "FORBIDDEN_R1_DEPENDENCY {n}"
        if ci.isUnsafe || ci.isPartial then throwError "DISALLOWED_CLOSURE_CONSTANT {n}"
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
    return (seen.size,axioms)
  let (count,ax) ← walk owned false
  let roots := #[`Poincare4D.SBA5.stageBaseData_of_A1R2,
    `Poincare4D.SBA5.stageBase_of_leavesR2, `Poincare4D.SBA5.smoothStage_of_leavesR2]
  let (rootCount,rootAx) ← walk roots true
  match env.find? gap with
  | some (.defnInfo v) => unless v.type.isProp do throwError "GAP_IS_NOT_PROP"
  | _ => throwError "GAP_IS_NOT_A_DEFINITION"
  let some ci := env.find? `Poincare4D.SBA5.stageBase_of_leavesR2 | throwError "MISSING_FINAL_THEOREM"
  unless ci.isTheorem && ci.type.getUsedConstants.contains gap do
    throwError "FINAL_THEOREM_MUST_RETAIN_EXPLICIT_R2_GAP"
  logInfo m!"AUDIT_R2_PASS owned={owned.size} theorems={theorems} closure={count} axioms={ax}"
  logInfo m!"R2_ROOTS_PASS closure={rootCount} axioms={rootAx}; no R1 collar, R1 targets or old residual"
  logInfo "CONDITIONAL: StageBase constructed from A1; only openness and two relative compatibility families remain."
