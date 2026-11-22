import DGPAtlasEmbedding
import DGPAtlasSmoothing
import DGPAttachFill
import DGPBadParameters
import DGPBasic
import DGPChartAvoidance
import DGPChartFamily
import DGPChartSmoothing
import DGPCompactCompare
import DGPComplex
import DGPConclusion
import DGPEmbeddedStability
import DGPFamilyEmbedding
import DGPFamilyRegular
import DGPFamilyUse
import DGPHalfFaceObstruction
import DGPI5
import DGPI5BoundaryWitness
import DGPI5CollarAssembly
import DGPI5Witness
import DGPInterior
import DGPJetStability
import DGPLevelFamily
import DGPLevelWindow
import DGPMarked
import DGPMotion
import DGPNativeAvoidance
import DGPNativeStability
import DGPNullAvoidance
import DGPRegularizeDisk
import DGPReparametrize
import DGPShellJets
import DGPStatements
import DGPWitness
import I3CActualDiskPreparation
import I3CAdmitted
import I3CAmbientField
import I3CAnchorWords
import I3CAudit
import I3CAudit2
import I3CAudit3
import I3CBatchConclusion
import I3CBatchRefine
import I3CCapLift
import I3CChartJet
import I3CChartParameters
import I3CChartVectors
import I3CClosedCellPaths
import I3CCompactPathCover
import I3CComponents
import I3CContinuation
import I3CCoreHomotopy
import I3CDiskCover
import I3CDiskGeneralPosition
import I3CDiskOverlap
import I3CDoubleField
import I3CDoubleFlow
import I3CFieldGluing
import I3CFiniteDiskCharts
import I3CFiniteLoopAssembly
import I3CFlowRank
import I3CFrontierRegularRead
import I3CGeometry
import I3CHalfCocore
import I3CHalfTwoAttach
import I3CHalfTwoSubtract
import I3CHighSideMotion
import I3CInteriorSiteChart
import I3CLevelMotion
import I3CLocalAmbientExtension
import I3CLocalPathNull
import I3CLoopPresentation
import I3CMarkedInteriorPush
import I3CMixedObstruction
import I3CNativeChartDisk
import I3COpenPath
import I3CPaired
import I3CPairedObstruction
import I3CParameterIFT
import I3CPatchWords
import I3CRadialRetract
import I3CReduction
import I3CRelativeChart
import I3CRelativeLevelRead
import I3CRelativeSubdivision
import I3CRetainedDisks
import I3CScalarRegular
import I3CSharedDGP
import I3CShortHeight
import I3CStatements
import I3CStrip
import I3CTransitionWords
import Lean

/-! The lead's acceptance gate `AcceptH1DiskGeneralPosition` for the worker scope `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i3_chain_r16`. Compiled in the lead's environment (the
worker's objects last). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`DGPAtlasEmbedding, `DGPAtlasSmoothing, `DGPAttachFill, `DGPBadParameters, `DGPBasic, `DGPChartAvoidance, `DGPChartFamily, `DGPChartSmoothing, `DGPCompactCompare, `DGPComplex, `DGPConclusion, `DGPEmbeddedStability, `DGPFamilyEmbedding, `DGPFamilyRegular, `DGPFamilyUse, `DGPHalfFaceObstruction, `DGPI5, `DGPI5BoundaryWitness, `DGPI5CollarAssembly, `DGPI5Witness, `DGPInterior, `DGPJetStability, `DGPLevelFamily, `DGPLevelWindow, `DGPMarked, `DGPMotion, `DGPNativeAvoidance, `DGPNativeStability, `DGPNullAvoidance, `DGPRegularizeDisk, `DGPReparametrize, `DGPShellJets, `DGPStatements, `DGPWitness, `I3CActualDiskPreparation, `I3CAdmitted, `I3CAmbientField, `I3CAnchorWords, `I3CAudit, `I3CAudit2, `I3CAudit3, `I3CBatchConclusion, `I3CBatchRefine, `I3CCapLift, `I3CChartJet, `I3CChartParameters, `I3CChartVectors, `I3CClosedCellPaths, `I3CCompactPathCover, `I3CComponents, `I3CContinuation, `I3CCoreHomotopy, `I3CDiskCover, `I3CDiskGeneralPosition, `I3CDiskOverlap, `I3CDoubleField, `I3CDoubleFlow, `I3CFieldGluing, `I3CFiniteDiskCharts, `I3CFiniteLoopAssembly, `I3CFlowRank, `I3CFrontierRegularRead, `I3CGeometry, `I3CHalfCocore, `I3CHalfTwoAttach, `I3CHalfTwoSubtract, `I3CHighSideMotion, `I3CInteriorSiteChart, `I3CLevelMotion, `I3CLocalAmbientExtension, `I3CLocalPathNull, `I3CLoopPresentation, `I3CMarkedInteriorPush, `I3CMixedObstruction, `I3CNativeChartDisk, `I3COpenPath, `I3CPaired, `I3CPairedObstruction, `I3CParameterIFT, `I3CPatchWords, `I3CRadialRetract, `I3CReduction, `I3CRelativeChart, `I3CRelativeLevelRead, `I3CRelativeSubdivision, `I3CRetainedDisks, `I3CScalarRegular, `I3CSharedDGP, `I3CShortHeight, `I3CStatements, `I3CStrip, `I3CTransitionWords]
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
  liftIO <| IO.println "LEAD_ACCEPT_ACCEPTH1DISKGENERALPOSITION_PASS"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.H1.Handle.DGP.diskGeneralPosition_holds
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

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.H1.Handle.DGP.diskGeneralPosition_holds\t{axs}\tCLOSURE_OK {visited}"
