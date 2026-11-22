import R10FUnaryMark
import R10FRawCollarModel
import R10FSanity
import Lean

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace Poincare4D.R10FAudit2

open Set Topology TopologicalSpace
open Lean Elab Command
open scoped ContinuousMap Manifold ContDiff
open OriginalCountableMorseDecomposition Section10Skeleton H2R5Port
open H1.Handle.H1F (anchoredOriginalRealization)
open R10F R10F.RawStages R10F.FixedLift
open FiniteBranchingPlumbingTower ThreadingContract

run_cmd do
  unless Lean.versionString == "4.35.0" do throwError "Wrong Lean version {Lean.versionString}"
  let cwd ← liftIO IO.currentDir
  let scope := if cwd.fileName == some "probe" then cwd / ".." / ".." else cwd
  let hashes ← liftIO <| IO.Process.output {
    cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", "STATEMENT_FREEZE.sha256"],
    cwd := some (scope / "..") }
  unless hashes.exitCode == 0 do throwError "Accepted statement freeze failed {hashes.stdout}"

  let env := (← getEnv).setExporting false
  let origin (n m : Name) : CommandElabM Unit := do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
      throwError "Missing or wrong origin for {n}, expected {m}"
  let exactType (n m : Name) (stx : TSyntax `term) : CommandElabM Unit := do
    origin n m
    let some ci := env.find? n | throwError "Missing declaration {n}"
    unless (← liftTermElabM do
      let e ← Term.elabType stx
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      if e.hasMVar then throwError "Unresolved expected type for {n}"
      Meta.isDefEq ci.type e) do
      throwError "Exact-type mismatch for {n}"
    logInfo m!"R10F2_EXACT_TYPE {n}"

  exactType ``rawStageComparison `R10FRawStages (← `(
    (T : LevelTree) → Rectification T 5 → PlacementContractR3.RawStageComparison T))
  exactType ``zeroComparison_mark `R10FRawZero (← `(
    ∀ (T : LevelTree) (a : PlacementContractR3.RootTorus T),
      zeroComparison T (PlacementContractR3.rootMark T 0 a) = Consumers.rootAttaching T 0 a))
  exactType ``hasMarkedLift_iff `R10FFixedLift (← `(
    ∀ {N : Type} [TopologicalSpace N] {Q : LevelTree} {F : FramedTower N Q}
      {G : PlacementContractR3.GeometricTower Q 5} (S : PlacementContractR4.SourcePlacementR4 G),
      (∃ P : MarkedStageChoice F, Nonempty (PlacementContractR4.CollarLiftR4 P.collar S)) ↔
        ∃ (B : PlacementContractR3.RawStageComparison Q) (A : RawClosedFrame F), Conditions A B S))
  exactType ``unary_wide_rawClosedFrame `R10FRawCollarModel (← `(
    ∃ F : FramedTower (Stage JointAssociation.unary 5) JointAssociation.unary,
      F.cut = FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks JointAssociation.unary) / 2 ∧
        Nonempty (RawClosedFrame F)))

  exactType ``H4R4.suppliedThreadingTarget_of_leaves `R10FH4Port (← `(
    ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
      [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {S₀ S₁ : Set (W U)}
      {Q : LevelTree} {hQ : CoreCassonTarget.NoTerminalVertices Q},
      ∀ (seed : OriginalRealization U)
        (ρ : ThreadingRequestR3 (anchoredOriginalRealization seed) S₀ S₁ Q),
        AnchoredLeaves seed ρ hQ → H4R4.suppliedThreadingTarget ρ))

  for n in #[``H4R4.PlacementInput, ``H4R4.Produced, ``H4R4.H4Output,
      ``H4R4.suppliedThreadingTarget_of_leaves, ``H4R4.h4_assembly,
      ``H4R4.relativeStandardOfLeaves, ``H4R4.H4Output.minus_same_tower] do
    origin n `R10FH4Port
  for n in #[``unary_firstStage_no_uncorrected_mark_read, ``unary_first_parent_center,
      ``unary_first_core_data_insufficient, ``unary_firstBridge_iff] do origin n `R10FUnaryMark
  origin ``FullCollarBinding `R10FLeaves
  origin ``H45.TowerTube.returned `H45Assembly
  origin ``ActualCorrectedFrontier.successorHomeomorph `ActualCorrectedStageAdjunction

  origin `Poincare4D.R10F.audit2MissingSentinel `R10FH4Port

  let owned := #[`R10FH4Port, `R10FRawZero, `R10FAdjunction, `R10FRawStages, `R10FUnaryMark,
    `R10FFixedLift, `R10FRawCollarModel]
  let mut roots : Array Name := #[]
  for m in owned do
    let some idx := env.getModuleIdx? m | throwError "Missing owned module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data for {m}"
    if data.constNames.isEmpty then throwError "No declarations in {m}"
    for n in data.constNames do
      origin n m
      let some ci := env.find? n | throwError "Missing owned declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Disallowed owned declaration {n}"
    roots := roots ++ data.constNames

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let excluded := #[`Poincare4D.PlacementContract.SBRetainedGeometry,
    `Poincare4D.PlacementContractR2.RetainedGeometry, `Poincare4D.H45.Threaded,
    `Poincare4D.H2R5PortBridge.PlacementInput, `Poincare4D.R10F.frontierIdentitySpecification,
    `Poincare4D.R10F.compactExtensionSpecification]
  let mut work := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !work.isEmpty do
    let n := work.back!
    work := work.pop
    unless seen.contains n do
      seen := seen.insert n
      if excluded.contains n then throwError "Forbidden legacy or undecided dependency {n}"
      let some ci := env.find? n | throwError "Unresolved closure declaration {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Disallowed transitive declaration {n}"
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
        unless seen.contains d do work := work.push d
      for e in values.push ci.type do
        for d in e.getUsedConstants do
          unless seen.contains d do work := work.push d
  for n in [``FullCollarBinding, ``CollarEndpoint.ofCommonQuotient,
      ``ActualCorrectedFrontier.successorHomeomorph, ``H45.TowerTube.returned] do
    unless seen.contains n do throwError "Missing intended dependency {n}"
  logInfo m!"R10F_AUDIT2_PASS owned={roots.size} closure={seen.size} axioms={axioms.toArray}"

end Poincare4D.R10FAudit2
