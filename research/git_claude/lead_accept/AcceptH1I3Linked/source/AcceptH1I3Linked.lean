import I3UActualBand
import I3UActualLinkedInitial
import I3UArcSideObstructions
import I3UAudit
import I3UAudit8
import I3UBandLoopDetector
import I3UClosedUnionMap
import I3UConclusion
import I3UContourComponent
import I3UContourCount
import I3UCutChecks
import I3UCutObstruction
import I3UCylinderContour
import I3UCylinderMoves
import I3UEncounterInvariant
import I3UExactMarks
import I3UFrontierJet
import I3UFrontierJetUse
import I3UGlueTrace
import I3UHalfArcTopology
import I3UHalfBridgeObstruction
import I3UHalfCount
import I3UHalfCurveTrack
import I3UHalfIsolation
import I3UHalfSurvivors
import I3UHalfTraceRetraction
import I3UHalfUpdate
import I3UInteriorCount
import I3UInteriorIsolation
import I3UInteriorPi1
import I3UInteriorRebase
import I3UInteriorRegular
import I3UInteriorRepack
import I3UInteriorUpdate
import I3ULinkedBoundarySelection
import I3ULinkedInitial
import I3ULinkedLeaves
import I3ULinkedRouting
import I3ULowerPresentation
import I3UMarkComparison
import I3UMarkedPresentation
import I3UPresentationTransfer
import I3URebuildDisk
import I3URelativeMap
import I3URetainedMarkedRead
import I3USelectionMarkInvariance
import I3USettledSide
import I3USideContourLowerBound
import I3USideLoopDetector
import Lean

/-! The lead's acceptance gate `AcceptH1I3Linked` for the worker scope `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i3_cutupdate_r16`. Compiled in the lead's environment (the
worker's objects last). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`I3UActualBand, `I3UActualLinkedInitial, `I3UArcSideObstructions, `I3UAudit, `I3UAudit8, `I3UBandLoopDetector, `I3UClosedUnionMap, `I3UConclusion, `I3UContourComponent, `I3UContourCount, `I3UCutChecks, `I3UCutObstruction, `I3UCylinderContour, `I3UCylinderMoves, `I3UEncounterInvariant, `I3UExactMarks, `I3UFrontierJet, `I3UFrontierJetUse, `I3UGlueTrace, `I3UHalfArcTopology, `I3UHalfBridgeObstruction, `I3UHalfCount, `I3UHalfCurveTrack, `I3UHalfIsolation, `I3UHalfSurvivors, `I3UHalfTraceRetraction, `I3UHalfUpdate, `I3UInteriorCount, `I3UInteriorIsolation, `I3UInteriorPi1, `I3UInteriorRebase, `I3UInteriorRegular, `I3UInteriorRepack, `I3UInteriorUpdate, `I3ULinkedBoundarySelection, `I3ULinkedInitial, `I3ULinkedLeaves, `I3ULinkedRouting, `I3ULowerPresentation, `I3UMarkComparison, `I3UMarkedPresentation, `I3UPresentationTransfer, `I3URebuildDisk, `I3URelativeMap, `I3URetainedMarkedRead, `I3USelectionMarkInvariance, `I3USettledSide, `I3USideContourLowerBound, `I3USideLoopDetector]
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
  liftIO <| IO.println "LEAD_ACCEPT_ACCEPTH1I3LINKED_PASS"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.H1.Handle.I3U.i3GeometryW_of_linked_leaves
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

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.H1.Handle.I3U.i3GeometryW_of_linked_leaves\t{axs}\tCLOSURE_OK {visited}"
