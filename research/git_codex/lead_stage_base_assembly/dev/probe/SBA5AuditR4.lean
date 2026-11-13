import SBA5R4BoundaryReduction
import SBA5R4Assembly
import SBA5R3ParentClip
import SBA5ResidualR2Reduction
import Lean
noncomputable section
namespace Poincare4D.SBA5.AuditR4
open SmoothStageLead ParentCollarLead
open FiniteBranchingPlumbingTower (LevelTree)
theorem forget_exact : pcollA2CertifiedTargetR2 → pcollA2TargetR2 := pcollA2TargetR2_of_certified
theorem stage_exact : pcollA2CertifiedTargetR2 → R4.ParentCompatibilityTargetR4 → stageBaseTarget :=
  R4.stageBase_of_A2certified_and_parentR4
theorem smooth_exact : pcollA2CertifiedTargetR2 → R4.ParentCompatibilityTargetR4 → smoothStageTarget :=
  R4.smoothStage_of_A2certified_and_parentR4
theorem target_exact : R4.ParentCompatibilityTargetR4 ↔
    ∀ (hA1 : SBase.A1) (T : LevelTree) (m : ℕ) (s : SeamIndex T m) (P : R2.Parent s),
      ParentJunctionCertified P → ∃ Q : R2.ParentCharts s (R3.concreteHalves s P),
        ∀ τ j, Compat (Q.chart τ) ((baseOfA1Certified T m hA1).chart j) := Iff.rfl
theorem junction_open_exact (j : Bool) (δ ρ η : ℝ) : IsOpen (jBoxR2 j δ ρ η) :=
  R4.junctionBox_isOpen j δ ρ η
end Poincare4D.SBA5.AuditR4
open Lean Elab Command in
run_cmd do
  let root := "/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_stage_base_assembly"
  for manifest in #["GAP_FREEZE.sha256", "SOURCE_FREEZE.sha256", "GAP_R2_FREEZE.sha256",
    "SOURCE_R2_FREEZE.sha256", "INPUTS_R2_FREEZE.sha256", "SOURCE_RESIDUAL_R2_FREEZE.sha256",
    "GAP_FREEZE_R3.sha256", "SOURCE_R3_FREEZE.sha256", "STATEMENT_FREEZE_R4.sha256", "SOURCE_R4_FREEZE.sha256"] do
    let r ← liftIO <| IO.Process.output {
      cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", manifest], cwd := some root }
    unless r.exitCode == 0 do throwError "FREEZE_FAILURE {manifest}: {r.stdout} {r.stderr}"
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`SBA5Transport, `SBA5Gluing, `SBA5AtlasTransport,
    `SBA5ChildInjectivity, `SBA5Injectivity, `SBA5BaseR2, `SBA5TransportR2, `SBA5ChildChartsR2,
    `SBA5IncidenceR2, `SBA5OpenSeamsR2, `SBA5AvoidanceR2, `SBA5BoundaryR2, `SBA5TopologyR2,
    `SBA5GapR2, `SBA5AssemblyR2, `SBA5ResidualR2Choice, `SBA5ResidualR2ChildClosed,
    `SBA5ResidualR2OpenCover, `SBA5ResidualR2Transport, `SBA5ResidualR2Certified, `SBA5ResidualR2Reduction,
    `SBA5BaseR3, `SBA5GapR3, `SBA5R3ChartTools, `SBA5R3Halves, `SBA5R3ChildGeometry, `SBA5R3RimFacts, `SBA5R3RimCompat, `SBA5R3OuterCompat, `SBA5R3ChildRaw, `SBA5R3ChildTransport, `SBA5R3ParentFacts, `SBA5R3ParentClip, `SBA5R3ParentReduction, `SBA5AssemblyR3, `SBA5R4Certified, `SBA5R4Statements, `SBA5R4Assembly, `SBA5R4JunctionInverse, `SBA5R4ParentModels, `SBA5R4ParentRawChart, `SBA5R4ParentTransport, `SBA5R4ModelCoordinates, `SBA5R4RawReduction, `SBA5R4BoundaryReduction]
  let mut owned := #[`Poincare4D.SBA5.AuditR4.forget_exact,
    `Poincare4D.SBA5.AuditR4.stage_exact, `Poincare4D.SBA5.AuditR4.smooth_exact,
    `Poincare4D.SBA5.AuditR4.target_exact, `Poincare4D.SBA5.AuditR4.junction_open_exact]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let ns := env.header.moduleData[i]!.constNames
        if ns.isEmpty then throwError "EMPTY_OWNED_MODULE {m}"
        owned := owned ++ ns
    unless found do throwError "MISSING_OWNED_MODULE {m}"
  let gaps := #[`Poincare4D.SBA5.R4.ParentCompatibilityTargetR4]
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
    `Poincare4D.SBA5.stageBase_of_leavesR2, `Poincare4D.SBA5.smoothStage_of_leavesR2,
    `Poincare4D.SBA5.R3.CollarResidualTargetR3, `Poincare4D.SBA5.R3.ParentCompatibilityTargetR3,
    `Poincare4D.SBA5.stageBase_of_leavesR3_of_residual,
    `Poincare4D.SBA5.smoothStage_of_leavesR3_of_residual,
    `Poincare4D.SBA5.smoothStage_of_A2_junction_and_parent]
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
  let (rootCount,rootAx) ← walk #[`Poincare4D.ParentCollarLead.pcollA2TargetR2_of_certified,
    `Poincare4D.SBA5.R4.smoothStage_of_A2certified_and_parentR4,
    `Poincare4D.SBA5.R4.certified_junction_local_inverse,
    `Poincare4D.SBA5.R4.parent_cone_inverse,
    `Poincare4D.SBA5.R4.parent_local_model_inverse,
    `Poincare4D.SBA5.R4.parent_outside_model_inverse,
    `Poincare4D.SBA5.R4.parentChart_eq_transport,
    `Poincare4D.SBA5.R4.parentCompatibilityTargetR4_of_shape_compat,
    `Poincare4D.SBA5.R4.parent_compat_of_canonical_and_boundary] true
  for n in #[`Poincare4D.SBA5.R4.parentCompatibilityTargetR4_holds,
    `Poincare4D.SBA5.R4.smoothStage_of_A2certified] do
    if (env.find? n).isSome then throwError "UNEXPECTED_UNPROVED_CLAIM {n}"
  let src ← liftIO <| IO.FS.readFile (root ++ "/source/SBA5R4Certified.lean")
  let imports := src.splitOn "\n" |>.filter (fun s => s.startsWith "import ")
  unless imports == ["import PCollStatementsR2"] do throwError "CERTIFIED_IMPORT_INTERFACE_CHANGED"
  logInfo m!"AUDIT_R4_PASS owned={owned.size} theorems={theorems} closure={count} axioms={ax}"
  logInfo m!"ROOTS_R4_PASS closure={rootCount} axioms={rootAx}"
  logInfo "PARTIAL_R4: certified assembly and analytic inverses proved, raw parent transitions remain open."
