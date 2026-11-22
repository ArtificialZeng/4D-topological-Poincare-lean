import RGAActualRetained
import RGACertifiedReduction
import RGAConsumerExamples
import RGASanity
import Lean

/-!
# Throwing Audit for `LEAD-R16-AGY-RETAINED` (`RGAAudit`)

Verifies:
1. Lean version 4.35.0 and `STATEMENT_FREEZE.sha256` integrity via `shasum -a 256 -c`.
2. Exact types (`Meta.isDefEq`) and module origins for all T1–T4 deliverable declarations.
3. Open targets (`sourceTheorem51TargetR4`, `controlledSBPlacementTargetR4`,
   `ActualCertifiedStageCompat`, `IntrinsicRegularMatchesOffLimit`) remain open definitions.
4. Every owned declaration across all 7 RGA modules and their entire transitive closure contain
   no `sorryAx`, `unsafe`, `partial`, `implemented_by`, or nonstandard axioms; only
   `propext`, `Classical.choice`, `Quot.sound` occur.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.PlacementContractR4
open Lean Elab Command Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices)
open DifferentialGeometry.Topology
open PlacementContractR3
  (GeometricTower SBDefiningData AdmissibleCollar RawStageComparison FrameAgreement)

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let root := "/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_retained_geometry_r4_agy"
  let expectedFreeze :=
    "d9cb7b07c12cd4a51f917113e6d74ef3de8b3d5bf0183589410271e33537b02e  source/RGAStatements.lean\n"
  let actualFreeze ← liftIO <| IO.FS.readFile (root ++ "/STATEMENT_FREEZE.sha256")
  unless actualFreeze == expectedFreeze do
    throwError "STATEMENT_FREEZE.sha256 mismatch: {actualFreeze}"
  let shasum ← liftIO <| IO.Process.output {
    cmd := "/usr/bin/shasum"
    args := #["-a", "256", "-c", root ++ "/STATEMENT_FREEZE.sha256"]
    cwd := some root }
  unless shasum.exitCode == 0 do
    throwError "Frozen statement bytes changed: {shasum.stdout} {shasum.stderr}"

  let env := (← getEnv).setExporting false
  let check (n m : Name) (stx : TSyntax `term) : CommandElabM Unit := do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected declaration origin {n}"
    let some ci := env.find? n | throwError "Missing declaration {n}"
    unless (← liftTermElabM do
      let expected ← Term.elabType stx
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type for {n}"
      Meta.isDefEq ci.type expected) do
      throwError "Exact type mismatch for {n}: {ci.type}"
    logInfo m!"EXACT_TYPE_PASS {n}"

  -- T1 exact frozen types
  check ``RetainedGeometryR4.regular_eq `RGAStatements (← `(
    ∀ {T : LevelTree} {D : SBDefiningData T} (self : RetainedGeometryR4 D),
      self.regular = (D.q '' D.limitSet)ᶜ))
  check ``sourceTheorem51TargetR4 `RGAStatements (← `(Prop))
  check ``controlledSBPlacementTargetR4 `RGAStatements (← `(Prop))
  check ``ActualCertifiedStageCompat `RGAStatements (← `(
    ∀ (T : LevelTree), NoTerminalVertices T → Prop))
  check ``IntrinsicRegularMatchesOffLimit `RGAStatements (← `(
    ∀ {T : LevelTree}, SBDefiningData T → Prop))

  -- T2 exact types (unconditional explicit + compiled reduction for actualSBDefiningData)
  check ``retainedGeometryR4_explicit `RGAActualRetained (← `(
    ∀ (T : LevelTree) (hT : NoTerminalVertices T),
      Nonempty (RetainedGeometryR4 (ActualStableStage.definingData T hT))))
  check ``exists_actualSBDefiningData_with_retainedGeometryR4 `RGAActualRetained (← `(
    ∀ (T : LevelTree) (hT : NoTerminalVertices T),
      ∃ D : SBDefiningData T, D.region = CorrectedPresentation.definingRegion T ∧
        (∀ n, HEq (D.finiteModel n) (CassonDesignRealization.ArbitraryTree.actualFiniteModel T n)) ∧
        Nonempty (RetainedGeometryR4 D)))
  check ``retainedGeometryR4_actual_of_stageCompat `RGACertifiedReduction (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T),
      ActualCertifiedStageCompat T hT →
        Nonempty (RetainedGeometryR4 (ActualSBDefining.actualSBDefiningData T hT))))

  -- T3 exact types (adapters + real consumer theorems)
  check ``r3ToR1SBDefiningData `RGAAdapters (← `(
    ∀ {T : LevelTree} (D : SBDefiningData T),
      RawSBDataBridge D → PlacementContract.SBDefiningData T))
  check ``r4ToR2SourcePlacement `RGAAdapters (← `(
    ∀ {Q : LevelTree} {G3 : GeometricTower Q 5} {G2 : PlacementContractR2.GeometricTower Q 5}
      (S : SourcePlacementR4 G3),
      SourcePlacementR4ToR2Bridge S G2 → PlacementContractR2.SourcePlacement G2))
  check ``beta_geometry_iff_interiorConditions_r3 `RGAConsumerExamples (← `(
    ∀ {T : LevelTree} (D : SBDefiningData T) (br : RawSBDataBridge D)
      (B : ActualBetaDesign.BetaPresentation (r3ToR1SBDefiningData D br))
      {Y X : Type} [MetricSpace Y] [MetricSpace X]
      (r : B.Space ≃ₜ Y) (m : X ≃ₜ D.Retained) (q : C(X, Y)),
      (∀ x, q x = ActualBetaDesign.realizedBetaMap B r (m x)) →
      (BetaInterior.BetaInteriorGeometry B ↔
        BetaLocalization.InteriorConditions q (m ⁻¹' B.Interior))))
  check ``beta_recognition_of_compact_core_r3 `RGAConsumerExamples (← `(
    ∀ {T : LevelTree} (D : SBDefiningData T) (br : RawSBDataBridge D)
      (B : ActualBetaDesign.BetaPresentation (r3ToR1SBDefiningData D br))
      {Y : Type} [MetricSpace Y] (r : B.Space ≃ₜ Y)
      (X : Type) [MetricSpace X] (m : X ≃ₜ D.Retained) (q : C(X, Y)),
      (∀ x, q x = ActualBetaDesign.realizedBetaMap B r (m x)) →
      ∀ (U : Set X), IsProperMap q → Function.Surjective q →
        IsOpen U → IsOpen (q '' U) → q ⁻¹' (q '' U) = U →
        (∀ x, x ∉ U → ∀ z, q z = q x → z = x) →
        ∀ (S₀ T₀ : Type) [MetricSpace S₀] [CompactSpace S₀] [MetricSpace T₀] [CompactSpace T₀]
          (d : BetaSphereBridge.CompactCoreData q U (m ⁻¹' range B.collar) S₀ T₀),
          BetaSphereBridge.UniformRelative d.f d.C →
          ActualBetaDesign.actualBetaRecognitionTarget B r))
  check ``jointAssociation_beta_common_instantiation_r4 `RGAConsumerExamples (← `(
    ∀ {Q : LevelTree} {G3 : GeometricTower Q 5} {G2 : PlacementContractR2.GeometricTower Q 5}
      (S : SourcePlacementR4 G3) (br : SourcePlacementR4ToR2Bridge S G2)
      (O : JointAssociation.OrderedAssociation S.tree)
      {Y : Type} [MetricSpace Y]
      (M : JointAssociation.Meeting O (r4ToR2SourcePlacement S br).defining Y)
      {N X : Type} [TopologicalSpace N] [TopologicalSpace X]
      {F : ThreadingContract.FramedTower N Q}
      (P : ThreadingContract.OpenCassonPlacement F X)
      (model : X ≃ₜ S.defining.Retained)
      (C : M.ConsumerBinding P model),
      M.recognitionTarget →
        ActualBetaDesign.actualBetaToCommonQuotientTarget M.B P model
          (JointAssociation.Meeting.ConsumerBinding.qAlpha M C)))
  check ``sourcePlacementR4_retainedStage_openEmbedding_r2 `RGAConsumerExamples (← `(
    ∀ {Q : LevelTree} {G3 : GeometricTower Q 5} {G2 : PlacementContractR2.GeometricTower Q 5}
      (S : SourcePlacementR4 G3) (br : SourcePlacementR4ToR2Bridge S G2),
      IsOpenEmbedding (r4ToR2SourcePlacement S br).retainedStageMap))

  -- T4 exact types (general openness, containment, intrinsic inclusion, projection)
  check ``isOpen_offLimit_general `RGASanity (← `(
    ∀ {T : LevelTree} (D : SBDefiningData T), IsOpen ((D.q '' D.limitSet)ᶜ)))
  check ``retained_subset_offLimit_general `RGASanity (← `(
    ∀ {T : LevelTree} (D : SBDefiningData T), D.Retained ⊆ (D.q '' D.limitSet)ᶜ))
  check ``RetainedGeometryR4.isOpen_regular `RGASanity (← `(
    ∀ {T : LevelTree} {D : SBDefiningData T} (R : RetainedGeometryR4 D), IsOpen R.regular))
  check ``RetainedGeometryR4.retained_subset_regular `RGASanity (← `(
    ∀ {T : LevelTree} {D : SBDefiningData T} (R : RetainedGeometryR4 D), D.Retained ⊆ R.regular))
  check ``RetainedGeometryR4.regular_subset_intrinsic `RGASanity (← `(
    ∀ {T : LevelTree} {D : SBDefiningData T} (R : RetainedGeometryR4 D),
      R.regular ⊆ {x : D.K | ∃ c : OpenPartialHomeomorph (EuclideanHalfSpace 4) D.K, x ∈ c.target}))
  check ``ControlledSBPlacementR4.toPlacement `RGASanity (← `(
    ∀ {Q : LevelTree} {G : GeometricTower Q 5} {N : Type} [TopologicalSpace N]
      {F : ThreadingContract.FramedTower N Q} {C : AdmissibleCollar Q F.cut}
      (P : ControlledSBPlacementR4 G C) (B : RawStageComparison Q),
      FrameAgreement F B C → ThreadingContract.OpenCassonPlacement F P.source.defining.Retained))

  -- Open targets remain open definitions
  let ns := `Poincare4D.PlacementContractR4
  for short in #[`sourceTheorem51TargetR4, `collarLiftTargetR4, `controlledSBPlacementTargetR4,
      `ActualCertifiedStageCompat, `IntrinsicRegularMatchesOffLimit] do
    let n := ns ++ short
    match env.find? n with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Open target changed declaration kind {n}"
    if env.contains (ns ++ Name.mkSimple (short.getString! ++ "_holds")) then
      throwError "Unexpected existence producer {n}"
    logInfo m!"OPEN_TARGET_DEF {n}"

  -- Owned modules & full transitive closure safety/axiom audit
  let owned := #[`RGAStatements, `RGAActualRetained, `RGACertifiedCompat,
    `RGACertifiedReduction, `RGAAdapters, `RGAConsumerExamples, `RGASanity]
  let mut roots : Array Name := #[]
  for m in owned do
    let some idx := env.getModuleIdx? m | throwError "Missing owned module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {m}"
    if data.constNames.isEmpty then throwError "Empty owned module {m}"
    for n in data.constNames do
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
        throwError "Unexpected declaration origin {n}"
      let some ci := env.find? n | throwError "Unresolved owned declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected owned declaration {n}"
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
      if ci.isUnsafe || ci.isPartial then throwError "Rejected closure declaration {n}"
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
  for a in axioms.toList do
    unless allowed.contains a do throwError "Disallowed axiom {a}"

  logInfo m!"RGAAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"
  logInfo m!"STATEMENT_FREEZE_VERIFIED; SOURCE_THEOREM51_R4_OPEN; ORIGINAL_POINCARE_INCOMPLETE"

#print axioms retainedGeometryR4_explicit
#print axioms retainedGeometryR4_actual_of_stageCompat
#print axioms r3ToR1SBDefiningData
#print axioms r4ToR2SourcePlacement
#print axioms beta_geometry_iff_interiorConditions_r3
#print axioms beta_recognition_of_compact_core_r3
#print axioms jointAssociation_beta_common_instantiation_r4
#print axioms isOpen_offLimit_general
#print axioms retained_subset_offLimit_general
#print axioms RetainedGeometryR4.regular_subset_intrinsic

end Poincare4D.PlacementContractR4
