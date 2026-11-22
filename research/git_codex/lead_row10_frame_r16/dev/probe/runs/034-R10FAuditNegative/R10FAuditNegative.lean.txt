import R10FSanity
import R10FSourceChecks
import Lean

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace Poincare4D.R10FAudit

open Lean Elab Command Set Topology TopologicalSpace R10F
open FiniteBranchingPlumbingTower ThreadingContract PlacementContractR3 PlacementContractR4
open scoped Manifold ContDiff ContinuousMap

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let cwd ← liftIO IO.currentDir
  let root := if cwd.fileName == some "probe" then cwd / ".." / ".." else cwd
  let statementFreeze := "68ad7e8ff54a404d910ff76572e31bc4de039265bd2e6058de36cbbad5473ac2  source/R10FLeaves.lean\n"
  unless (← liftIO <| IO.FS.readFile (root / "STATEMENT_FREEZE.sha256")) == statementFreeze do
    throwError "The R10F freeze record has changed"
  let verify (path : System.FilePath) (manifest : String) : CommandElabM Unit := do
    let result ← liftIO <| IO.Process.output {
      cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", manifest], cwd := some path }
    unless result.exitCode == 0 do
      throwError "Freeze verification failed for {manifest}: {result.stdout}{result.stderr}"
  verify root "STATEMENT_FREEZE.sha256"
  verify "/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_retained_geometry_r4_cx"
    "STATEMENT_FREEZE.sha256"
  verify "/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_retained_geometry_r4_canonical"
    "CONSUMERS_FREEZE.sha256"

  let env := (← getEnv).setExporting false
  let checkOrigin (n m : Name) : CommandElabM Unit := do
    let some i := env.getModuleIdx? m | throwError "Missing module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some i.toNat do
      throwError "Unexpected origin for {n}; expected {m}"
  let checkType (n m : Name) (stx : TSyntax `term) : CommandElabM Unit := do
    checkOrigin n m
    let some ci := env.find? n | throwError "Missing declaration {n}"
    unless (← liftTermElabM do
      let expected ← Term.elabType stx
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type for {n}"
      Meta.isDefEq ci.type expected) do
      throwError "Type changed for {n}: {ci.type}"
    logInfo m!"EXACT_TYPE_PASS {n}"

  checkType ``row10Target_of_leaves `R10FFrame (← `(
    ∀ {N : Type} [TopologicalSpace N] {Q : LevelTree}
      {F : FramedTower N Q} {hQ : CoreCassonTarget.NoTerminalVertices Q},
      Leaves F hQ →
      ∃ (S : SourceChoice Q hQ) (A : MarkedStageChoice F) (L : CollarLiftR4 A.collar S.source),
        Nonempty (RelativeOpenStandard
          ((⟨S.source, L⟩ : ControlledSBPlacementR4 _ A.collar).toPlacement A.raw A.frame_agreement))))
  checkType ``inhabitedShrinkingDiagram `R10FSanity (← `(
    Nonempty (AdmissibleDiagram DiagramSphere DiagramSphere DiagramSphere)))
  checkType ``actualRetainedSeed `R10FSanity (← `(
    ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T),
      DefinesActual (ActualStableStage.definingData T hT) ∧
      Nonempty (RetainedGeometryR4 (ActualStableStage.definingData T hT)) ∧
      Nonempty (ActualBetaDesignR4.BetaPresentationR4 (ActualStableStage.definingData T hT))))

  for n in #[``SourceChoice, ``MarkedStageChoice, ``AssociationChoice, ``MeetingChoice,
      ``FullCollarBinding, ``SphereChoice, ``SphereControlOn, ``Leaves,
      ``Leaves.placement, ``anchoredRow10Target, ``AnchoredLeaves] do
    checkOrigin n `R10FLeaves
  for n in #[``RetainedGeometryR4, ``SourcePlacementR4, ``sourceTheorem51TargetR4,
      ``controlledSBPlacementTargetR4] do
    checkOrigin n `RGXStatements
  for n in #[``JointAssociationR4.MeetingR4, ``JointAssociationR4.GeometricAssociationR4,
      ``ActualBetaDesignR4.betaSphereControlTargetR4] do
    checkOrigin n `RGCConsumers

  for n in #[``stockBinding_isEmpty_of_wideCut, ``wideFrameNormalization_sanity,
      ``unaryAlphaInput, ``actualAnchor_sanity, ``frameCollar_nonempty] do
    checkOrigin n `R10FSanity

  let imports : Array (Name × Name) := #[
    (``ActualAlphaDesign.actualAlphaRecognition_holds, `ActualAlphaRecognition),
    (``IdealDesign.idealStepThree_holds, `IdealStepThree),
    (``BetaCappedLayers.stereo_band_layer, `BandPreservation),
    (``BetaCappedLayers.capTransport, `BetaCutCapTransport),
    (``ActualBetaDesignR4.actualBetaRecognition_of_layers_r4, `RGCBetaDirect),
    (``CollarEndpoint.ofCommonQuotient, `CollarEndpoint),
    (``ThreadingContract.chosenHandleOfRelative, `ThreadingTransport),
    (``H1.Handle.H1F.anchoredOriginalRealization, `H1FAnchoredRealization)]
  for (n, m) in imports do checkOrigin n m

  checkOrigin `Poincare4D.R10F.missingAuditSentinel `R10FFrame

  let ownedMods := #[`R10FLeaves, `R10FCapped, `R10FFrame,
    `R10FModelFrame, `R10FNormalization, `R10FSanity, `R10FSourceChecks]
  let mut roots : Array Name := #[]
  for m in ownedMods do
    let some idx := env.getModuleIdx? m | throwError "Missing owned module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing owned module data {m}"
    if data.constNames.isEmpty then throwError "Empty owned module {m}"
    for n in data.constNames do
      checkOrigin n m
      let some ci := env.find? n | throwError "Missing owned declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Disallowed owned declaration {n}"
    roots := roots ++ data.constNames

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
  for n in [``ActualAlphaDesign.actualAlphaRecognition_holds, ``IdealDesign.idealStepThree_holds,
      ``BetaSphereBridge.sphereUniform_holds,
      ``BetaCappedLayers.stereo_band_layer, ``BetaCappedLayers.capTransport,
      ``CollarEndpoint.ofCommonQuotient] do
    unless seen.contains n do throwError "Missing accepted proof dependency {n}"
  logInfo m!"R10F_AUDIT_PASS owned={roots.size} closure={seen.size} axioms={axioms.toArray}"

end Poincare4D.R10FAudit
