import SBA5ResidualR2Reduction
import SBA5ResidualR2Certified
import SBA5ResidualR2Transport
import PCollHomeo
import Lean
noncomputable section
namespace Poincare4D.SBA5.AuditResidualR2
open SmoothStageLead ParentCollarLead
open FiniteBranchingPlumbingTower (LevelTree)
theorem openness_exact {T : LevelTree} {m : ℕ} (s : SeamIndex T m) (H : R2.Halves s) :
    R2.CollarOpenness s H := R2.collarOpenness_holds s H
theorem reduction_exact : R2.CollarResidualTargetR2 ↔ R2.CompatibilityOnlyTargetR2 :=
  R2.collarResidualTargetR2_iff_compatibility
theorem a4_supplier : SBase.A4 := SBase.a4_holds
theorem homeo_supplier : pcollCornerHomeoTarget := pcollCornerHomeo_holds
end Poincare4D.SBA5.AuditResidualR2
open Lean Elab Command in
run_cmd do
  let root := "/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_stage_base_assembly"
  for manifest in #["GAP_FREEZE.sha256", "SOURCE_FREEZE.sha256", "GAP_R2_FREEZE.sha256",
    "SOURCE_R2_FREEZE.sha256", "INPUTS_R2_FREEZE.sha256", "SOURCE_RESIDUAL_R2_FREEZE.sha256"] do
    let r ← liftIO <| IO.Process.output {
      cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", manifest], cwd := some root }
    unless r.exitCode == 0 do throwError "FREEZE_FAILURE {manifest}: {r.stdout} {r.stderr}"
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`SBA5Transport, `SBA5Gluing, `SBA5AtlasTransport,
    `SBA5ChildInjectivity, `SBA5Injectivity, `SBA5BaseR2, `SBA5TransportR2, `SBA5ChildChartsR2,
    `SBA5IncidenceR2, `SBA5OpenSeamsR2, `SBA5AvoidanceR2, `SBA5BoundaryR2, `SBA5TopologyR2,
    `SBA5GapR2, `SBA5AssemblyR2, `SBA5ResidualR2Choice, `SBA5ResidualR2ChildClosed,
    `SBA5ResidualR2OpenCover, `SBA5ResidualR2Transport, `SBA5ResidualR2Certified, `SBA5ResidualR2Reduction]
  let mut owned := #[`Poincare4D.SBA5.AuditResidualR2.openness_exact,
    `Poincare4D.SBA5.AuditResidualR2.reduction_exact, `Poincare4D.SBA5.AuditResidualR2.a4_supplier,
    `Poincare4D.SBA5.AuditResidualR2.homeo_supplier]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let ns := env.header.moduleData[i]!.constNames
        if ns.isEmpty then throwError "EMPTY_OWNED_MODULE {m}"
        owned := owned ++ ns
    unless found do throwError "MISSING_OWNED_MODULE {m}"
  let gaps := #[`Poincare4D.SBA5.R2.CollarResidualTargetR2, `Poincare4D.SBA5.R2.CompatibilityOnlyTargetR2]
  let mut theorems : Nat := 0
  for n in owned do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "DISALLOWED_OWNED_DECLARATION {n}"
    if ci.isTheorem then theorems := theorems + 1
    for g in gaps do
      if ci.type == mkConst g then throwError "UNEXPECTED_UNCONDITIONAL_COMPATIBILITY_INHABITANT {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let forbiddenR1 : Array Name := #[`Poincare4D.ParentCollarLead.ParentCollar,
    `Poincare4D.ParentCollarLead.pcollA2Target, `Poincare4D.ParentCollarLead.pcollA3JunctionTarget,
    `Poincare4D.ParentCollarLead.pcollParentHalfTarget, `Poincare4D.SBA5.AssemblyResidualTarget,
    `Poincare4D.SBA5.stageBase_of_leaves, `Poincare4D.SBA5.smoothStage_of_leaves]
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
        if let some value := ci.value? (allowOpaque := true) then pending := pending ++ value.getUsedConstants
        match ci with
        | .inductInfo v => pending := pending ++ v.ctors.toArray
        | .recInfo v => for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
        | _ => pure ()
    unless axioms.size == 3 do throwError "EXPECTED_STD3 {axioms}"
    return (seen.size,axioms)
  let (count,ax) ← walk owned false
  let (rootCount,rootAx) ← walk #[`Poincare4D.SBA5.R2.collarOpenness_holds,
    `Poincare4D.SBA5.R2.raw_transition_to_selected_base,
    `Poincare4D.SBA5.R2.certifiedRawAtlas_of_A1,
    `Poincare4D.SBA5.R2.collarResidualTargetR2_iff_compatibility] true
  let fields := getStructureFields env `Poincare4D.SBA5.RawAtlas
  unless fields.size == 5 do throwError "RAW_ATLAS_INTERFACE_CHANGED {fields}"
  for f in #[`I, `chart, `cover, `good, `compat] do
    unless (env.find? (`Poincare4D.SBA5.RawAtlas ++ f)).isSome do throwError "MISSING_RAW_FIELD {f}"
  for n in #[`Poincare4D.SBA5.R2.collarResidualTargetR2_holds, `Poincare4D.SBA5.stageBase_of_leavesR3] do
    if (env.find? n).isSome then throwError "UNEXPECTED_R3_CLAIM {n}"
  logInfo m!"AUDIT_RESIDUAL_R2_PASS owned={owned.size} theorems={theorems} closure={count} axioms={ax}"
  logInfo m!"ROOTS_PASS closure={rootCount} axioms={rootAx}; no R1 dependencies"
  logInfo m!"RAW_ATLAS_FIELDS {fields}"
  logInfo "PARTIAL: openness proved; two compatibility families unresolved; frozen residual and R3 not claimed."
