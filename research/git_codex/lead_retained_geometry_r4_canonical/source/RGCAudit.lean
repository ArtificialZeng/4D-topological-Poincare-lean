import RGCPort
import RGCCertifiedCompat
import RGCConsumers
import RGCConsumerTheorems
import RGCBetaDirect
import RGCFlatDiskHelpers
import RGCActualBetaWitness
import RGCNonVacuity
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace Poincare4D.RGCAudit
open Lean Elab Command Set Topology
open scoped Manifold ContDiff ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices)
open PlacementContractR3 (GeometricTower SBDefiningData AdmissibleCollar RawStageComparison FrameAgreement)
open PlacementContractR4
open ActualSBDefining (actualSBDefiningData)
open ActualStableStage (definingData)
open ActualBetaDesignR4 JointAssociation JointAssociationR4 R4NonVacuity

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let cwd ← liftIO IO.currentDir
  let root := if cwd.fileName == some "probe" then cwd / ".." / ".." else cwd
  let expectedFreeze := "feb8155bc59a413b6d2fda9f696f599aa7ba8eccefbbf9930672d30a023ae66c  source/RGCConsumers.lean\n"
  unless (← liftIO <| IO.FS.readFile (root / "CONSUMERS_FREEZE.sha256")) == expectedFreeze do
    throwError "Changed CONSUMERS_FREEZE.sha256"
  let shasumRes ← liftIO <| IO.Process.output {
    cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", "CONSUMERS_FREEZE.sha256"], cwd := some root }
  unless shasumRes.exitCode == 0 do
    throwError "Failed CONSUMERS_FREEZE verification: {shasumRes.stdout} {shasumRes.stderr}"
  let rgxRoot : System.FilePath := "/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_retained_geometry_r4_cx"
  let rgxCheck ← liftIO <| IO.Process.output {
    cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", "STATEMENT_FREEZE.sha256"], cwd := some rgxRoot }
  unless rgxCheck.exitCode == 0 do
    throwError "Failed canonical RGXStatements freeze check: {rgxCheck.stdout} {rgxCheck.stderr}"

  let env := (← getEnv).setExporting false
  let checkOrigin (n m : Name) : CommandElabM Unit := do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected declaration origin for {n} (expected {m})"
  let check (n m : Name) (stx : TSyntax `term) : CommandElabM Unit := do
    checkOrigin n m
    let some ci := env.find? n | throwError "Missing declaration {n}"
    unless (← liftTermElabM do
      let expected ← Term.elabType stx
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type for {n}"
      Meta.isDefEq ci.type expected) do
      throwError "Exact type mismatch for {n}: {ci.type}"
    logInfo m!"EXACT_TYPE_PASS {n}"

  -- Verify canonical R4 contract comes directly from RGXStatements (imported, not copied)
  for n in #[``RetainedGeometryR4, ``SourcePlacementR4, ``CollarLiftR4, ``ControlledSBPlacementR4] do
    checkOrigin n `RGXStatements

  -- T1 checks
  check ``exists_actualSBDefiningData_with_retainedGeometryR4 `RGCPort (← `(
    ∀ (T : LevelTree) (hT : NoTerminalVertices T),
      ∃ D : SBDefiningData T, D.region = CorrectedPresentation.definingRegion T ∧
        (∀ n, HEq (D.finiteModel n) (CassonDesignRealization.ArbitraryTree.actualFiniteModel T n)) ∧
        Nonempty (RetainedGeometryR4 D)))
  check ``RetainedGeometryR4.nonempty_regular `RGCPort (← `(
    ∀ {T : LevelTree} {D : SBDefiningData T} (R : RetainedGeometryR4 D), Nonempty R.regular))
  check ``RetainedGeometryR4.regular_subset_intrinsic `RGCPort (← `(
    ∀ {T : LevelTree} {D : SBDefiningData T} (R : RetainedGeometryR4 D),
      R.regular ⊆ {x : D.K | ∃ c : OpenPartialHomeomorph (EuclideanHalfSpace 4) D.K, x ∈ c.target}))
  check ``r3ToR1_K_eq `RGCPort (← `(
    ∀ {T : LevelTree} (D : SBDefiningData T) (B : RawSBDataBridge D),
      (r3ToR1SBDefiningData D B).K = D.K))
  check ``r3ToR1_retained_eq `RGCPort (← `(
    ∀ {T : LevelTree} (D : SBDefiningData T) (B : RawSBDataBridge D),
      (r3ToR1SBDefiningData D B).Retained = D.Retained))
  check ``r3ToR1_positiveFrontier_eq `RGCPort (← `(
    ∀ {T : LevelTree} (D : SBDefiningData T) (B : RawSBDataBridge D),
      (r3ToR1SBDefiningData D B).positiveFrontier = D.positiveFrontier))
  check ``r3ToR1_closedAttaching_eq `RGCPort (← `(
    ∀ {T : LevelTree} (D : SBDefiningData T) (B : RawSBDataBridge D),
      (r3ToR1SBDefiningData D B).closedAttaching = D.closedAttaching))
  check ``r3ToR1_openAttaching_eq `RGCPort (← `(
    ∀ {T : LevelTree} (D : SBDefiningData T) (B : RawSBDataBridge D),
      (r3ToR1SBDefiningData D B).openAttaching = D.openAttaching))
  checkOrigin ``beta_geometry_iff_interiorConditions_r3 `RGCPort
  checkOrigin ``beta_recognition_of_compact_core_r3 `RGCPort
  check ``certOffChart_compat `RGCCertifiedCompat (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T), ActualCertifiedStageCompat T hT →
      ∀ (n m : ℕ) (e : (actualSBDefiningData T hT).FiniteChart n)
        (f : (actualSBDefiningData T hT).FiniteChart m),
        SmoothStageLead.Compat (certifiedOffLimitChart hT n e) (certifiedOffLimitChart hT m f)))
  check ``actualCertifiedStageCompat_iff_certifiedOffLimitCompatibility `RGCCertifiedCompat (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T),
      ActualCertifiedStageCompat T hT ↔ CertifiedOffLimitCompatibility hT))
  check ``retainedGeometryR4_actual_of_stageCompat `RGCCertifiedCompat (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T), ActualCertifiedStageCompat T hT →
      Nonempty (RetainedGeometryR4 (actualSBDefiningData T hT))))

  -- T2 frozen consumer statements and re-proved theorems
  check ``BetaPresentationR4 `RGCConsumers (← `(∀ {T : LevelTree}, SBDefiningData T → Type))
  check ``JointAssociationR4.GeometricAssociationR4 `RGCConsumers (← `(
    ∀ {T : LevelTree}, OrderedAssociation T → SBDefiningData T → Type))
  check ``JointAssociationR4.geometricAssociationProducerTargetR4 `RGCConsumers (← `(
    ∀ {Q : LevelTree} {G : GeometricTower Q 5}, SourcePlacementR4 G → Prop))
  check ``JointAssociationR4.MeetingR4 `RGCConsumers (← `(
    ∀ {T : LevelTree}, OrderedAssociation T → SBDefiningData T → (Y : Type) → [MetricSpace Y] → Type))
  check ``JointAssociationR4.BranchBindingR4 `RGCConsumers (← `(
    ∀ {T : LevelTree} {O : OrderedAssociation T} {D : SBDefiningData T},
      GeometricAssociationR4 O D → {Y : Type} → [MetricSpace Y] → MeetingR4 O D Y → Type))
  check ``JointAssociationR4.jointAssociationMeetingProducerTargetR4 `RGCConsumers (← `(
    ∀ {Q : LevelTree} {G : GeometricTower Q 5} (source : SourcePlacementR4 G)
      {N X : Type} [TopologicalSpace N] [TopologicalSpace X]
      {F : ThreadingContract.FramedTower N Q},
      ThreadingContract.OpenCassonPlacement F X → (X ≃ₜ source.defining.Retained) → Prop))
  for n in #[``BetaPresentationR4.quotient_q, ``BetaPresentationR4.q_eq_iff,
      ``BetaPresentationR4.singleton_off_support, ``BetaPresentationR4.q_eq_iff_of_mem_support,
      ``BetaPresentationR4.compact_frontier_singleton, ``BetaPresentationR4.sphere_infty_singleton,
      ``alpha_instantiation_r4, ``descent_unique_r4, ``selected_descent_r4,
      ``beta_design_instantiation_r4, ``MeetingR4.ConsumerBinding.protected_consumer,
      ``MeetingR4.ConsumerBinding.collar_commutes,
      ``MeetingR4.ConsumerBinding.beta_common_instantiation,
      ``controlledSBPlacementR4_beta_common_of_meeting,
      ``SourcePlacementR4.retainedStage_openEmbedding] do
    checkOrigin n `RGCConsumerTheorems
  for n in #[``geometry_iff_interiorConditions_r4, ``beta_recognition_of_compact_core_r4,
      ``actualBetaRecognition_of_layers_r4] do
    checkOrigin n `RGCBetaDirect

  -- T3 non-vacuity explicit-atlas instantiations
  check ``nonempty_betaPresentationR4_explicit `RGCActualBetaWitness (← `(
    ∀ (T : LevelTree) (hT : NoTerminalVertices T),
      Nonempty (BetaPresentationR4 (definingData T hT))))
  check ``unary_explicit_data_nonempty `RGCNonVacuity (← `(
    Nonempty (RetainedGeometryR4 (definingData unary unary_nonterminal)) ∧
      Nonempty (BetaPresentationR4 (definingData unary unary_nonterminal)) ∧
      Nonempty (GeometricTower unary 5) ∧
      Nonempty (OrderedAssociation unary)))
  check ``explicit_finiteInKR4_embedding `RGCNonVacuity (← `(
    ∀ (T : LevelTree) (hT : NoTerminalVertices T) (m : ℕ),
      IsEmbedding (finiteInKR4 (definingData T hT) m)))
  checkOrigin ``explicit_retained_and_beta `RGCNonVacuity
  checkOrigin ``explicit_beta_endPoint_singleton `RGCNonVacuity
  checkOrigin ``explicit_finiteInKR4_mem_regular `RGCNonVacuity
  checkOrigin ``unary_meeting_design_instantiation `RGCNonVacuity
  checkOrigin ``explicit_row10_beta_common_of_meeting `RGCNonVacuity
  checkOrigin ``unary_retained_regular_sanity `RGCNonVacuity

  -- Full owned-module + transitive closure axiom/safety walk
  let ownedMods : Array Name := #[
    `RGCPort, `RGCCertifiedCompat, `RGCConsumers, `RGCConsumerTheorems,
    `RGCBetaDirect, `RGCFlatDiskHelpers, `RGCActualBetaWitness, `RGCNonVacuity]
  let mut roots : Array Name := #[]
  for m in ownedMods do
    let some idx := env.getModuleIdx? m | throwError "Missing owned module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing moduleData {m}"
    if data.constNames.isEmpty then throwError "Empty owned module {m}"
    for n in data.constNames do
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
        throwError "Origin mismatch for {n}"
      let some ci := env.find? n | throwError "Missing owned declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Disallowed owned declaration {n}"
    roots := roots ++ data.constNames
    logInfo m!"OWNED_MODULE {m} declarations={data.constNames.size}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unresolved closure declaration {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Disallowed closure declaration {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Unexpected axiom {n}"
        axioms := axioms.insert n
      let values := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match ci with
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.map RecursorRule.ctor
        | _ => []
      for d in structural do
        unless seen.contains d do pending := pending.push d
      for e in values.push ci.type do
        for d in e.getUsedConstants do
          unless seen.contains d do pending := pending.push d
  logInfo m!"RGC_AUDIT_PASS owned={roots.size} closure={seen.size} axioms={axioms.toArray}"

end Poincare4D.RGCAudit
