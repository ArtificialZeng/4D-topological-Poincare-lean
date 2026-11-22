import R3CAssembly
import R3CAssemblyR31
import R3CAudit
import R3CAudit2
import R3CAudit3
import R3CB4ArcBoundary
import R3CB4B5Pipeline
import R3CB4Charts
import R3CB4ClearedStep
import R3CB4CoincidentModel
import R3CB4CoreBoundary
import R3CB4DoubleChart
import R3CB4DualModel
import R3CB4EuclideanRegular
import R3CB4ExtendedCore
import R3CB4Initial
import R3CB4InitialCrossings
import R3CB4LocalBase
import R3CB4Model
import R3CB4ModelNegligible
import R3CB4Moves
import R3CB4PairSelection
import R3CB4PassageModel
import R3CB4PatchMove
import R3CB4PlanarArc
import R3CB4PositiveDescent
import R3CB4Reduction
import R3CB4SimpleDualChart
import R3CB4SmoothingWindows
import R3CB4SourceArcs
import R3CB4StageInterior
import R3CB4SupportedMove
import R3CB4TwoPortRead
import R3CB4WhitneyDisk
import R3CB4WhitneyLoop
import R3CB4WhitneyPassage
import R3CB4WholeTrack
import R3CB4b
import R3CB5CrossPatch
import R3CB5CrossingTree
import R3CB5LowerGerm
import R3CB5MarkedRead
import R3CB5Neighbourhood
import R3CB5RootContact
import R3CB5SimultaneousPatches
import R3CB5StagePaste
import R3CB7R31Witness
import R3CB7ReviewProbe
import R3CB8ActualCut
import R3CB8ActualSuccessor
import R3CB8AnnulusExtension
import R3CB8AttachmentTop
import R3CB8ChainAppend
import R3CB8ContactInStage
import R3CB8CorrectionReduction
import R3CB8InnerFrontier
import R3CB8LastHit
import R3CB8MatchedBoundary
import R3CB8RadialContact
import R3CB8RaySeparation
import R3CB8RightFaceJets
import R3CB8ShadowConsumer
import R3CB8ShadowCut
import R3CB8ShadowRays
import R3CB8TopCoordinates
import R3CB8TopStage
import R3CB9LastTower
import R3CBoundaryDome
import R3CCollarPushWitness
import R3CCollars
import R3CGraft
import R3CGraftInhabit
import R3CInhabit
import R3CInwardWitness
import R3CRadialTrack
import R3CRow3
import R3CStatements
import R3CStatementsR31
import Lean

/-! The lead's acceptance gate `AcceptRow34R31` for the worker scope `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_row34_contract_r3`. Compiled in the lead's environment (the
worker's objects last). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`R3CAssembly, `R3CAssemblyR31, `R3CAudit, `R3CAudit2, `R3CAudit3, `R3CB4ArcBoundary, `R3CB4B5Pipeline, `R3CB4Charts, `R3CB4ClearedStep, `R3CB4CoincidentModel, `R3CB4CoreBoundary, `R3CB4DoubleChart, `R3CB4DualModel, `R3CB4EuclideanRegular, `R3CB4ExtendedCore, `R3CB4Initial, `R3CB4InitialCrossings, `R3CB4LocalBase, `R3CB4Model, `R3CB4ModelNegligible, `R3CB4Moves, `R3CB4PairSelection, `R3CB4PassageModel, `R3CB4PatchMove, `R3CB4PlanarArc, `R3CB4PositiveDescent, `R3CB4Reduction, `R3CB4SimpleDualChart, `R3CB4SmoothingWindows, `R3CB4SourceArcs, `R3CB4StageInterior, `R3CB4SupportedMove, `R3CB4TwoPortRead, `R3CB4WhitneyDisk, `R3CB4WhitneyLoop, `R3CB4WhitneyPassage, `R3CB4WholeTrack, `R3CB4b, `R3CB5CrossPatch, `R3CB5CrossingTree, `R3CB5LowerGerm, `R3CB5MarkedRead, `R3CB5Neighbourhood, `R3CB5RootContact, `R3CB5SimultaneousPatches, `R3CB5StagePaste, `R3CB7R31Witness, `R3CB7ReviewProbe, `R3CB8ActualCut, `R3CB8ActualSuccessor, `R3CB8AnnulusExtension, `R3CB8AttachmentTop, `R3CB8ChainAppend, `R3CB8ContactInStage, `R3CB8CorrectionReduction, `R3CB8InnerFrontier, `R3CB8LastHit, `R3CB8MatchedBoundary, `R3CB8RadialContact, `R3CB8RaySeparation, `R3CB8RightFaceJets, `R3CB8ShadowConsumer, `R3CB8ShadowCut, `R3CB8ShadowRays, `R3CB8TopCoordinates, `R3CB8TopStage, `R3CB9LastTower, `R3CBoundaryDome, `R3CCollarPushWitness, `R3CCollars, `R3CGraft, `R3CGraftInhabit, `R3CInhabit, `R3CInwardWitness, `R3CRadialTrack, `R3CRow3, `R3CStatements, `R3CStatementsR31]
  let mut names : Array Name := #[]
  let mut found := 0
  for i in [0:env.header.moduleNames.size] do
    if workerMods.contains env.header.moduleNames[i]! then
      found := found + 1
      names := names ++ env.header.moduleData[i]!.constNames
  let mut count := 0
  for n in names do
    let some ci := env.find? n | throwError "Missing worker constant {n}"
    if ci.isAxiom then throwError "Worker axiom: {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
    count := count + 1
  let names' := names
  let check (p t m : Name) : CommandElabM Unit := do
    let some ci := env.find? p | throwError "Missing proof {p}"
    unless ci.type == mkConst t (ci.levelParams.map Level.param) do throwError "{p} does not have the frozen type {t}"
    unless names'.contains p do throwError "{p} is not in the worker modules"
    let some idx := env.getModuleIdxFor? t | throwError "Missing target {t}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Target {t} is not from module {m} (found {env.header.moduleNames[idx.toNat]!})"
    let axs ← collectAxioms p
    -- explicit constant-closure walk: collectAxioms skips unknown constants (Lean 4.35)
    let mut seen : Std.HashSet Name := {}
    let mut todo : Array Name := #[p]
    let mut visited := 0
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      if seen.contains c then continue
      seen := seen.insert c
      visited := visited + 1
      let some info := env.find? c | throwError "UNKNOWN CONSTANT {c} in the closure of {p}"
      let mut next := info.type.getUsedConstants
      match info with
      | .thmInfo v => next := next ++ v.value.getUsedConstants
      | .defnInfo v => next := next ++ v.value.getUsedConstants
      | .opaqueInfo v => next := next ++ v.value.getUsedConstants
      | _ => pure ()
      for d in next do
        unless seen.contains d do todo := todo.push d
    liftIO <| IO.println s!"ACCEPT\t{p} : {t}\t{axs}\tCLOSURE_OK {visited}"
  let body (n : Name) : Option (Array Name) :=
    match env.find? n with
    | some (.thmInfo v) => some v.value.getUsedConstants
    | some (.defnInfo v) => some v.value.getUsedConstants
    | _ => none
  let consumes (a b : Name) : CommandElabM Unit := do
    let some b0 := body a | throwError "Missing body {a}"
    let mut acc := b0
    let mut todo := b0.filter (fun c => names'.contains c && c != a)
    let mut done : Array Name := #[a]
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      if done.contains c then continue
      done := done.push c
      if let some bc := body c then
        acc := acc ++ bc
        todo := todo ++ bc.filter (fun d => names'.contains d && !done.contains d)
    unless acc.contains b do throwError "{a} does not consume {b}"


  liftIO <| IO.println s!"WORKER_MODULES\t{found}\tCONSTANTS\t{count}"
  liftIO <| IO.println "LEAD_ACCEPT_ACCEPTROW34R31_PASS"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.Row34R31.subTowerTarget_holds
  let mut seen : Std.HashSet Name := {}
  let mut todo : Array Name := #[p]
  let mut visited := 0
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    visited := visited + 1
    let some info := env.find? c | throwError "UNKNOWN CONSTANT {c} in the closure of {p}"
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial {c} in the closure of {p}"
    let mut next := info.type.getUsedConstants
    match info with
    | .thmInfo v => next := next ++ v.value.getUsedConstants
    | .defnInfo v => next := next ++ v.value.getUsedConstants
    | .opaqueInfo v => next := next ++ v.value.getUsedConstants
    | _ => pure ()
    for d in next do
      unless seen.contains d do todo := todo.push d
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.Row34R31.subTowerTarget_holds\t{axs}\tCLOSURE_OK {visited}"
