import SBA5R4Close3
import SBA5R3ParentClip
import SBA5ResidualR2Reduction
import Lean
noncomputable section
namespace Poincare4D.SBA5.AuditR4g
open SmoothStageLead ParentCollarLead
theorem locality_exact {X : Type*} [TopologicalSpace X] (e f : OpenPartialHomeomorph X H4) :
    Compat e f ↔ ∀ x ∈ e.source, x ∈ f.source →
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Compat (e.restr U) f := R4.compat_iff_neighborhood_restriction e f
theorem phase_exact {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}
    (P : ParentCollarR2 sign k N) (τ φ : ℝ) : Compat (R4.rawParentChart P τ) (R4.rawParentChart P φ) :=
  R4.rawParentChart_phase_compat P τ φ
theorem selected_exact {n : ℕ} {sign : Fin n → Bool} (A : R2.CertifiedRawAtlas sign) (i j : A.raw.I) :
    Compat (A.raw.chart i) (A.raw.chart j) := R4.selected_chart_compat A i j
theorem outside_exact : R4.BoundaryOutsideCaseTargetR4 := R4.boundaryOutsideCaseTargetR4_holds
theorem cone_exact : R4.BoundaryConeCaseTargetR4 := R4.boundaryConeCaseTargetR4_holds
theorem terminal_exact : pcollA2CertifiedTargetR2 → smoothStageTarget :=
  R4.smoothStage_of_A2certified
theorem endpoints_exact : R4.LocalEndpointTargetR4 := R4.localEndpointTargetR4_holds
theorem local_exact : R4.BoundaryLocalCaseTargetR4 := R4.boundaryLocalCaseTargetR4_holds
theorem parent_exact : R4.ParentCompatibilityTargetR4 := R4.parentCompatibilityTargetR4_holds
end Poincare4D.SBA5.AuditR4g
open Lean Elab Command in
run_cmd do
  let root := "/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_stage_base_assembly"
  for manifest in #["GAP_FREEZE.sha256", "SOURCE_FREEZE.sha256", "GAP_R2_FREEZE.sha256",
    "SOURCE_R2_FREEZE.sha256", "INPUTS_R2_FREEZE.sha256", "SOURCE_RESIDUAL_R2_FREEZE.sha256",
    "GAP_FREEZE_R3.sha256", "SOURCE_R3_FREEZE.sha256", "STATEMENT_FREEZE_R4.sha256", "SOURCE_R4_FREEZE.sha256", "SOURCE_R4b_FREEZE.sha256", "BOUNDARY_CASE_FREEZE_R4b.sha256", "SOURCE_R4c_FREEZE.sha256", "INPUTS_R3_FREEZE.sha256", "INPUTS_R4_FREEZE.sha256",
    "INPUTS_R4b_FREEZE.sha256", "INPUTS_R4c_FREEZE.sha256", "SOURCE_R4e_FREEZE.sha256", "INPUTS_R4e_FREEZE.sha256", "SOURCE_R4f_FREEZE.sha256", "INPUTS_R4f_FREEZE.sha256", "ENDPOINT_FREEZE_R4f.sha256", "SOURCE_R4g_FREEZE.sha256", "INPUTS_R4g_FREEZE.sha256"] do
    let r ← liftIO <| IO.Process.output {
      cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", manifest], cwd := some root }
    unless r.exitCode == 0 do throwError "FREEZE_FAILURE {manifest}: exit={r.exitCode}"
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`SBA5Transport, `SBA5Gluing, `SBA5AtlasTransport,
    `SBA5ChildInjectivity, `SBA5Injectivity, `SBA5BaseR2, `SBA5TransportR2, `SBA5ChildChartsR2,
    `SBA5IncidenceR2, `SBA5OpenSeamsR2, `SBA5AvoidanceR2, `SBA5BoundaryR2, `SBA5TopologyR2,
    `SBA5GapR2, `SBA5AssemblyR2, `SBA5ResidualR2Choice, `SBA5ResidualR2ChildClosed,
    `SBA5ResidualR2OpenCover, `SBA5ResidualR2Transport, `SBA5ResidualR2Certified, `SBA5ResidualR2Reduction,
    `SBA5BaseR3, `SBA5GapR3, `SBA5R3ChartTools, `SBA5R3Halves, `SBA5R3ChildGeometry, `SBA5R3RimFacts, `SBA5R3RimCompat, `SBA5R3OuterCompat, `SBA5R3ChildRaw, `SBA5R3ChildTransport, `SBA5R3ParentFacts, `SBA5R3ParentClip, `SBA5R3ParentReduction, `SBA5AssemblyR3, `SBA5R4Certified, `SBA5R4Statements, `SBA5R4Assembly, `SBA5R4JunctionInverse, `SBA5R4ParentModels, `SBA5R4ParentRawChart, `SBA5R4ParentTransport, `SBA5R4ModelCoordinates, `SBA5R4RawReduction, `SBA5R4BoundaryReduction, `SBA5R4CompatOnBridge, `SBA5R4CanonicalParams, `SBA5R4CanonicalBridge, `SBA5R4PhaseNormal, `SBA5R4BoundaryLocal, `SBA5R4BoundaryOutside, `SBA5R4BoundaryCone, `SBA5R4BoundaryCases, `SBA5R4ParentCompat2, `SBA5R4Terminal, `SBA5R4CommonLocality, `SBA5R4CertifiedCommon, `SBA5R4CommonLocal, `SBA5R4CommonOutside, `SBA5R4CommonCone, `SBA5R4PhaseChartCompat, `SBA5R4Final, `SBA5R4ShapeWindows, `SBA5R4ShapeNormal, `SBA5R4ShapePlumbing, `SBA5R4ShapeOuter, `SBA5R4ShapePortRep, `SBA5R4ShapePortCoordinates, `SBA5R4ShapePortGeometry, `SBA5R4CompatModel, `SBA5R4CompatPort, `SBA5R4CompatRim, `SBA5R4CompatShapes, `SBA5R4LiteralOutside, `SBA5R4ParentOutsideFace, `SBA5R4ModelNeighborhood, `SBA5R4CaseOutside, `SBA5R4OutsideDecode, `SBA5R4OutsideRecord, `SBA5R4OutsideStrict, `SBA5R4ConePinning, `SBA5R4PortModelPoint, `SBA5R4CaseCone, `SBA5R4CaseLocal, `SBA5R4Close, `SBA5R4PortRecordBridge, `SBA5R4DiskInverse, `SBA5R4PhysicalInverse, `SBA5R4ConeRadii, `SBA5R4ConeComplete, `SBA5R4LocalInverseBridge, `SBA5R4OpenBound, `SBA5R4TransitionExtensions, `SBA5R4LocalBounds, `SBA5R4LocalTransition, `SBA5R4LocalStrict, `SBA5R4EndpointFlat, `SBA5R4EndpointWeight, `SBA5R4EndpointGap, `SBA5R4Close2, `SBA5R4OpenModel, `SBA5R4GraphStrict, `SBA5R4EndpointScale, `SBA5R4EndpointSigma, `SBA5R4LocalPolarCoords, `SBA5R4LocalPolarDeriv, `SBA5R4LocalPortPin, `SBA5R4EndpointData, `SBA5R4EndpointPin, `SBA5R4Endpoint, `SBA5R4Close3]
  let newModules : Array Name := #[`SBA5R4ShapeWindows, `SBA5R4ShapeNormal, `SBA5R4ShapePlumbing, `SBA5R4ShapeOuter, `SBA5R4ShapePortRep, `SBA5R4ShapePortCoordinates, `SBA5R4ShapePortGeometry, `SBA5R4CompatModel, `SBA5R4CompatPort, `SBA5R4CompatRim, `SBA5R4CompatShapes, `SBA5R4LiteralOutside, `SBA5R4ParentOutsideFace, `SBA5R4ModelNeighborhood, `SBA5R4CaseOutside, `SBA5R4OutsideDecode, `SBA5R4OutsideRecord, `SBA5R4OutsideStrict, `SBA5R4ConePinning, `SBA5R4PortModelPoint, `SBA5R4CaseCone, `SBA5R4CaseLocal, `SBA5R4Close, `SBA5R4PortRecordBridge, `SBA5R4DiskInverse, `SBA5R4PhysicalInverse, `SBA5R4ConeRadii, `SBA5R4ConeComplete, `SBA5R4LocalInverseBridge, `SBA5R4OpenBound, `SBA5R4TransitionExtensions, `SBA5R4LocalBounds, `SBA5R4LocalTransition, `SBA5R4LocalStrict, `SBA5R4EndpointFlat, `SBA5R4EndpointWeight, `SBA5R4EndpointGap, `SBA5R4Close2, `SBA5R4OpenModel, `SBA5R4GraphStrict, `SBA5R4EndpointScale, `SBA5R4EndpointSigma, `SBA5R4LocalPolarCoords, `SBA5R4LocalPolarDeriv, `SBA5R4LocalPortPin, `SBA5R4EndpointData, `SBA5R4EndpointPin, `SBA5R4Endpoint, `SBA5R4Close3]
  let mut newOwned : Array Name := #[]
  let mut owned := #[`Poincare4D.SBA5.AuditR4g.locality_exact,
    `Poincare4D.SBA5.AuditR4g.phase_exact, `Poincare4D.SBA5.AuditR4g.selected_exact,
    `Poincare4D.SBA5.AuditR4g.terminal_exact, `Poincare4D.SBA5.AuditR4g.outside_exact, `Poincare4D.SBA5.AuditR4g.cone_exact, `Poincare4D.SBA5.AuditR4g.endpoints_exact,
    `Poincare4D.SBA5.AuditR4g.local_exact, `Poincare4D.SBA5.AuditR4g.parent_exact]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let ns := env.header.moduleData[i]!.constNames
        if ns.isEmpty then throwError "EMPTY_OWNED_MODULE {m}"
        owned := owned ++ ns
        if newModules.contains m then newOwned := newOwned ++ ns
    unless found do throwError "MISSING_OWNED_MODULE {m}"
  let gaps : Array Name := #[`Poincare4D.SmoothStageLead.smoothStageTarget]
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
  if env.header.moduleNames.contains `SBA5R4ParentCompat then throwError "EXCLUDED_MODULE_IMPORTED"
  let (count,ax) ← walk owned false
  let (rootCount,rootAx) ← walk #[`Poincare4D.SBA5.R4.compat_iff_neighborhood_restriction,
    `Poincare4D.SBA5.R4.common_boundary_iff_neighborhood,
    `Poincare4D.SBA5.R4.selected_common_chart_of_eq,
    `Poincare4D.SBA5.R4.literal_normal_pair_compat,
    `Poincare4D.SBA5.R4.boundaryLocalCaseTargetR4_iff_restrictions,
    `Poincare4D.SBA5.R4.boundaryOutsideCaseTargetR4_iff_restrictions,
    `Poincare4D.SBA5.R4.boundaryOutsideCaseTargetR4_of_interior_and_cone,
    `Poincare4D.SBA5.R4.boundaryConeCaseTargetR4_iff_restrictions,
    `Poincare4D.SBA5.R4.common_from_outside_coordinates,
    `Poincare4D.SBA5.R4.common_from_port_coordinates,
    `Poincare4D.SBA5.R4.common_boundary_from_centered_phase,
    `Poincare4D.SBA5.R4.smoothStage_of_A2certified_of_common_cases] true
  let (newCount,newAx) ← walk newOwned true
  logInfo m!"AUDIT_R4g_NEW closure={newCount} axioms={newAx}"
  for n in #[`Poincare4D.SBA5.R4.parentCompatibilityTargetR4_holds,
    `Poincare4D.SBA5.R4.smoothStage_of_A2certified,
    `Poincare4D.SBA5.R4.boundaryLocalCaseTargetR4_holds,
    `Poincare4D.SBA5.R4.localEndpointTargetR4_holds] do
    let some ci := env.find? n | throwError "MISSING_REQUIRED_THEOREM {n}"
    unless ci.isTheorem do throwError "REQUIRED_CONSTANT_NOT_THEOREM {n}"
  let fields := getStructureFields env `Poincare4D.SBA5.R2.CertifiedRawAtlas
  unless fields.size == 2 do throwError "CERTIFIED_FIELDS_CHANGED {fields}"
  logInfo m!"AUDIT_R4g_PASS owned={owned.size} theorems={theorems} closure={count} axioms={ax}"
  logInfo m!"ROOTS_R4g_PASS closure={rootCount} axioms={rootAx}"
  logInfo "CLOSED_R4g: local endpoints and parent compatibility proved; smoothStageTarget has only pcollA2CertifiedTargetR2 as hypothesis."
