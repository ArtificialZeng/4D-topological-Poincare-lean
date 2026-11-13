import SBA5AssemblyR3
import SBA5R3ParentClip
import SBA5ResidualR2Reduction
import Lean
noncomputable section
namespace Poincare4D.SBA5.AuditR3
open SmoothStageLead ParentCollarLead
open FiniteBranchingPlumbingTower (LevelTree)
theorem base_exact (hA1 : SBase.A1) (T : LevelTree) (m : ℕ) : Nonempty (StageBase T m) :=
  ⟨baseOfA1Certified T m hA1⟩
theorem child_exact {T : LevelTree} {m : ℕ} (s : SeamIndex T m) (P : R2.Parent s)
    (hA1 : SBase.A1) (E : R2.CollarEmbedding s (R3.concreteHalves s P))
    (τ θ : ℝ) (j : (baseOfA1Certified T m hA1).ι) :
    Compat (R2.childChart s (R3.concreteHalves s P) E τ θ)
      ((baseOfA1Certified T m hA1).chart j) :=
  R3.child_compat_certified_base s P hA1 E τ θ j
theorem parent_reduction_exact : R3.CollarResidualTargetR3 ↔ R3.ParentCompatibilityTargetR3 :=
  R3.collarResidualTargetR3_iff_parent
theorem stage_exact :
    SBase.A1 → SBase.A4 → pcollA2TargetR2 → pcollCornerSmoothTarget → pcollA3OutsideTarget →
      pcollA3JunctionTargetR2 → pcollParentHalfTargetR2 → R3.CollarResidualTargetR3 → stageBaseTarget :=
  stageBase_of_leavesR3_of_residual
theorem smooth_exact :
    SBase.A1 → SBase.A4 → pcollA2TargetR2 → pcollCornerSmoothTarget → pcollA3OutsideTarget →
      pcollA3JunctionTargetR2 → pcollParentHalfTargetR2 → R3.CollarResidualTargetR3 → smoothStageTarget :=
  smoothStage_of_leavesR3_of_residual
theorem terminal_exact :
    pcollA2TargetR2 → pcollA3JunctionTargetR2 → R3.ParentCompatibilityTargetR3 → smoothStageTarget :=
  smoothStage_of_A2_junction_and_parent
end Poincare4D.SBA5.AuditR3
open Lean Elab Command in
run_cmd do
  let root := "/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_stage_base_assembly"
  for manifest in #["GAP_FREEZE.sha256", "SOURCE_FREEZE.sha256", "GAP_R2_FREEZE.sha256",
    "SOURCE_R2_FREEZE.sha256", "INPUTS_R2_FREEZE.sha256", "SOURCE_RESIDUAL_R2_FREEZE.sha256",
    "GAP_FREEZE_R3.sha256", "SOURCE_R3_FREEZE.sha256"] do
    let r ← liftIO <| IO.Process.output {
      cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", manifest], cwd := some root }
    unless r.exitCode == 0 do throwError "FREEZE_FAILURE {manifest}: {r.stdout} {r.stderr}"
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`SBA5Transport, `SBA5Gluing, `SBA5AtlasTransport,
    `SBA5ChildInjectivity, `SBA5Injectivity, `SBA5BaseR2, `SBA5TransportR2, `SBA5ChildChartsR2,
    `SBA5IncidenceR2, `SBA5OpenSeamsR2, `SBA5AvoidanceR2, `SBA5BoundaryR2, `SBA5TopologyR2,
    `SBA5GapR2, `SBA5AssemblyR2, `SBA5ResidualR2Choice, `SBA5ResidualR2ChildClosed,
    `SBA5ResidualR2OpenCover, `SBA5ResidualR2Transport, `SBA5ResidualR2Certified, `SBA5ResidualR2Reduction,
    `SBA5BaseR3, `SBA5GapR3, `SBA5R3ChartTools, `SBA5R3Halves, `SBA5R3ChildGeometry, `SBA5R3RimFacts, `SBA5R3RimCompat, `SBA5R3OuterCompat, `SBA5R3ChildRaw, `SBA5R3ChildTransport, `SBA5R3ParentFacts, `SBA5R3ParentClip, `SBA5R3ParentReduction, `SBA5AssemblyR3]
  let mut owned := #[`Poincare4D.SBA5.AuditR3.base_exact, `Poincare4D.SBA5.AuditR3.child_exact,
    `Poincare4D.SBA5.AuditR3.parent_reduction_exact, `Poincare4D.SBA5.AuditR3.stage_exact,
    `Poincare4D.SBA5.AuditR3.smooth_exact, `Poincare4D.SBA5.AuditR3.terminal_exact]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let ns := env.header.moduleData[i]!.constNames
        if ns.isEmpty then throwError "EMPTY_OWNED_MODULE {m}"
        owned := owned ++ ns
    unless found do throwError "MISSING_OWNED_MODULE {m}"
  let gaps := #[`Poincare4D.SBA5.R3.CollarResidualTargetR3,
    `Poincare4D.SBA5.R3.ParentCompatibilityTargetR3]
  let mut theorems : Nat := 0
  for n in owned do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "DISALLOWED_OWNED_DECLARATION {n}"
    if ci.isTheorem then theorems := theorems + 1
    for g in gaps do
      if ci.type == mkConst g then throwError "UNEXPECTED_UNCONDITIONAL_GAP_INHABITANT {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let forbiddenOld : Array Name := #[`Poincare4D.ParentCollarLead.ParentCollar,
    `Poincare4D.ParentCollarLead.pcollA2Target, `Poincare4D.ParentCollarLead.pcollA3JunctionTarget,
    `Poincare4D.ParentCollarLead.pcollParentHalfTarget, `Poincare4D.SBA5.AssemblyResidualTarget,
    `Poincare4D.SBA5.stageBase_of_leaves, `Poincare4D.SBA5.smoothStage_of_leaves,
    `Poincare4D.SBA5.BaseR2.rawOfA1, `Poincare4D.SBA5.BaseR2.baseOfA1,
    `Poincare4D.SBA5.R2.CollarResidualTargetR2,
    `Poincare4D.SBA5.stageBase_of_leavesR2, `Poincare4D.SBA5.smoothStage_of_leavesR2]
  let walk (roots : Array Name) (rejectOld : Bool) : CommandElabM (Nat × Array Name) := do
    let mut pending := roots
    let mut seen : Std.HashSet Name := {}
    let mut axioms : Array Name := #[]
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      unless seen.contains n do
        seen := seen.insert n
        let some ci := env.find? n | throwError "UNKNOWN_CONSTANT_IN_CLOSURE {n}"
        if rejectOld && forbiddenOld.contains n then throwError "FORBIDDEN_OLD_DEPENDENCY {n}"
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
  let (rootCount,rootAx) ← walk #[`Poincare4D.SBA5.baseOfA1Certified,
    `Poincare4D.SBA5.raw_transition_to_certified_base,
    `Poincare4D.SBA5.R3.raw_child_compat_certified,
    `Poincare4D.SBA5.R3.child_compat_certified_base,
    `Poincare4D.SBA5.R3.collarResidualTargetR3_iff_parent,
    `Poincare4D.SBA5.stageBase_of_leavesR3_of_residual,
    `Poincare4D.SBA5.smoothStage_of_leavesR3_of_residual,
    `Poincare4D.SBA5.smoothStage_of_A2_junction_and_parent] true
  let fields := getStructureFields env `Poincare4D.SBA5.R2.CertifiedRawAtlas
  unless fields.size == 2 do throwError "CERTIFIED_ATLAS_INTERFACE_CHANGED {fields}"
  for f in #[`raw, `literal] do
    unless (env.find? (`Poincare4D.SBA5.R2.CertifiedRawAtlas ++ f)).isSome do
      throwError "MISSING_CERTIFICATE_FIELD {f}"
  for n in #[`Poincare4D.SBA5.R3.collarResidualTargetR3_holds,
    `Poincare4D.SBA5.stageBase_of_leavesR3, `Poincare4D.SBA5.smoothStage_of_leavesR3,
    `Poincare4D.SBA5.smoothStage_of_A2_and_junction,
    `Poincare4D.SBA5.R3.profile_local_extension] do
    if (env.find? n).isSome then throwError "UNEXPECTED_UNPROVED_CLAIM {n}"
  logInfo m!"AUDIT_R3_PASS owned={owned.size} theorems={theorems} closure={count} axioms={ax}"
  logInfo m!"ROOTS_R3_PASS closure={rootCount} axioms={rootAx}"
  logInfo m!"CERTIFIED_ATLAS_FIELDS {fields}"
  logInfo "PARTIAL_R3: child compatibility and openness proved, parent compatibility remains an explicit premise."
