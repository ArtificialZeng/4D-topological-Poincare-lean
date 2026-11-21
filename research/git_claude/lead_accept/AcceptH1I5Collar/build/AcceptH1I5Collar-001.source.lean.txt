import I5XActualAdjunction
import I5XActualInputs
import I5XAdjunctionHomology
import I5XAssembly
import I5XAudit
import I5XAudit2
import I5XAudit3
import I5XAudit4
import I5XAudit5
import I5XAudit5Germ
import I5XBallLowHomology
import I5XBoundaryFillObstruction
import I5XBoundaryTransport
import I5XBoundaryWitness
import I5XBoundaryWitnessModel
import I5XCarrierRecognition
import I5XCarrierRound
import I5XClearContours
import I5XClosedCellExtension
import I5XCollarActual
import I5XCollarAnchoredChart
import I5XCollarAnchoredDisk
import I5XCollarAnnularMap
import I5XCollarAssembly
import I5XCollarChartPlane
import I5XCollarCircleRead
import I5XCollarDegenerate
import I5XCollarExports
import I5XCollarExtendRead
import I5XCollarFreeHomotopy
import I5XCollarGermApproximation
import I5XCollarGermEquivalent
import I5XCollarGermFill
import I5XCollarInteriorAtlas
import I5XCollarInteriorPush
import I5XCollarInteriorRank
import I5XCollarLocalAvoidance
import I5XCollarNullTransfer
import I5XCollarPeriodicSlice
import I5XCollarPeriodicSmoothing
import I5XCollarPolar
import I5XCollarRadialJet
import I5XCollarRoundWitness
import I5XCollarSeedFinish
import I5XCollarSeedPaste
import I5XCollarShellStability
import I5XCollarSideInputs
import I5XCompactCover
import I5XCompactExcision
import I5XCompactProgram
import I5XContourExample
import I5XContourLeaf
import I5XContourRank
import I5XContourReduction
import I5XCoverGenerators
import I5XDiskAdjunction
import I5XDiskSites
import I5XDiskSurvivor
import I5XEndControl
import I5XFiniteLoopFamily
import I5XFrontierFG
import I5XFrontierPush
import I5XFundamentalGroupTools
import I5XHalfSpace
import I5XHalfSpaceExtension
import I5XInnermostTopology
import I5XInteriorFill
import I5XInteriorLoops
import I5XIsolatedContour
import I5XIsolatedContourData
import I5XLocalSmoothExtension
import I5XMarkedDisks
import I5XNoncompact
import I5XOffDiskComponent
import I5XPairedCocore
import I5XPairedContour
import I5XPairedDisk
import I5XPairedKernel
import I5XPairedProgram
import I5XPathClasses
import I5XPlanarClosure
import I5XPlanarComponents
import I5XPlanarOpen
import I5XPlanarSmoothing
import I5XPlanarZeroCollar
import I5XRadialEndpoint
import I5XRadialSigns
import I5XRankOne
import I5XReduction
import I5XRegularGerms
import I5XRegularSublevel
import I5XRelativeH2
import I5XRelativeScalarSard
import I5XRelativeTriple
import I5XRetractPi1
import I5XScalarComponents
import I5XScalarJordan
import I5XScalarRegionSigns
import I5XSeparateDisks
import I5XSideInvariants
import I5XStatements
import I5XSublevelBand
import I5XSublevelCarrier
import I5XSublevelClosedCell
import I5XSublevelProvider
import I5XSublevelSurface
import I5XTailAdjunction
import I5XThreeDiskAdjunction
import I5XTraceLowHomology
import I5XTraceRetract
import I5XTraceSide
import I5XTwoDiskAdjunction
import I5XUncutFamily
import Lean

/-! The lead's acceptance gate `AcceptH1I5Collar` for the worker scope `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx`. Compiled in the lead's environment (the
worker's objects last). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`I5XActualAdjunction, `I5XActualInputs, `I5XAdjunctionHomology, `I5XAssembly, `I5XAudit, `I5XAudit2, `I5XAudit3, `I5XAudit4, `I5XAudit5, `I5XAudit5Germ, `I5XBallLowHomology, `I5XBoundaryFillObstruction, `I5XBoundaryTransport, `I5XBoundaryWitness, `I5XBoundaryWitnessModel, `I5XCarrierRecognition, `I5XCarrierRound, `I5XClearContours, `I5XClosedCellExtension, `I5XCollarActual, `I5XCollarAnchoredChart, `I5XCollarAnchoredDisk, `I5XCollarAnnularMap, `I5XCollarAssembly, `I5XCollarChartPlane, `I5XCollarCircleRead, `I5XCollarDegenerate, `I5XCollarExports, `I5XCollarExtendRead, `I5XCollarFreeHomotopy, `I5XCollarGermApproximation, `I5XCollarGermEquivalent, `I5XCollarGermFill, `I5XCollarInteriorAtlas, `I5XCollarInteriorPush, `I5XCollarInteriorRank, `I5XCollarLocalAvoidance, `I5XCollarNullTransfer, `I5XCollarPeriodicSlice, `I5XCollarPeriodicSmoothing, `I5XCollarPolar, `I5XCollarRadialJet, `I5XCollarRoundWitness, `I5XCollarSeedFinish, `I5XCollarSeedPaste, `I5XCollarShellStability, `I5XCollarSideInputs, `I5XCompactCover, `I5XCompactExcision, `I5XCompactProgram, `I5XContourExample, `I5XContourLeaf, `I5XContourRank, `I5XContourReduction, `I5XCoverGenerators, `I5XDiskAdjunction, `I5XDiskSites, `I5XDiskSurvivor, `I5XEndControl, `I5XFiniteLoopFamily, `I5XFrontierFG, `I5XFrontierPush, `I5XFundamentalGroupTools, `I5XHalfSpace, `I5XHalfSpaceExtension, `I5XInnermostTopology, `I5XInteriorFill, `I5XInteriorLoops, `I5XIsolatedContour, `I5XIsolatedContourData, `I5XLocalSmoothExtension, `I5XMarkedDisks, `I5XNoncompact, `I5XOffDiskComponent, `I5XPairedCocore, `I5XPairedContour, `I5XPairedDisk, `I5XPairedKernel, `I5XPairedProgram, `I5XPathClasses, `I5XPlanarClosure, `I5XPlanarComponents, `I5XPlanarOpen, `I5XPlanarSmoothing, `I5XPlanarZeroCollar, `I5XRadialEndpoint, `I5XRadialSigns, `I5XRankOne, `I5XReduction, `I5XRegularGerms, `I5XRegularSublevel, `I5XRelativeH2, `I5XRelativeScalarSard, `I5XRelativeTriple, `I5XRetractPi1, `I5XScalarComponents, `I5XScalarJordan, `I5XScalarRegionSigns, `I5XSeparateDisks, `I5XSideInvariants, `I5XStatements, `I5XSublevelBand, `I5XSublevelCarrier, `I5XSublevelClosedCell, `I5XSublevelProvider, `I5XSublevelSurface, `I5XTailAdjunction, `I5XThreeDiskAdjunction, `I5XTraceLowHomology, `I5XTraceRetract, `I5XTraceSide, `I5XTwoDiskAdjunction, `I5XUncutFamily]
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
  liftIO <| IO.println "LEAD_ACCEPT_ACCEPTH1I5COLLAR_PASS"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.H1.Handle.I5X.i5GeometryW_of_diskGeneralPosition_and_circleGerms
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

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.H1.Handle.I5X.i5GeometryW_of_diskGeneralPosition_and_circleGerms\t{axs}\tCLOSURE_OK {visited}"
