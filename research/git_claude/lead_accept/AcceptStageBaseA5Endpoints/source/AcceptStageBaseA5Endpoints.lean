import SBA5Assembly
import SBA5AssemblyR2
import SBA5AssemblyR3
import SBA5AtlasTransport
import SBA5Audit
import SBA5AuditR2
import SBA5AuditR3
import SBA5AuditR4
import SBA5AuditR4b
import SBA5AuditR4c
import SBA5AuditR4e
import SBA5AuditR4f
import SBA5AuditR4g
import SBA5AvoidanceR2
import SBA5BaseR2
import SBA5BaseR3
import SBA5BoundaryR2
import SBA5ChildChartsR2
import SBA5ChildInjectivity
import SBA5Gap
import SBA5GapR2
import SBA5GapR3
import SBA5Gluing
import SBA5IncidenceR2
import SBA5Injectivity
import SBA5OpenSeamsR2
import SBA5R3ChartTools
import SBA5R3ChildGeometry
import SBA5R3ChildRaw
import SBA5R3ChildTransport
import SBA5R3Halves
import SBA5R3OuterCompat
import SBA5R3ParentClip
import SBA5R3ParentFacts
import SBA5R3ParentReduction
import SBA5R3RimCompat
import SBA5R3RimFacts
import SBA5R4Assembly
import SBA5R4BoundaryCases
import SBA5R4BoundaryCone
import SBA5R4BoundaryLocal
import SBA5R4BoundaryOutside
import SBA5R4BoundaryReduction
import SBA5R4CanonicalBridge
import SBA5R4CanonicalParams
import SBA5R4CaseCone
import SBA5R4CaseLocal
import SBA5R4CaseOutside
import SBA5R4Certified
import SBA5R4CertifiedCommon
import SBA5R4Close
import SBA5R4Close2
import SBA5R4Close3
import SBA5R4CommonCone
import SBA5R4CommonLocal
import SBA5R4CommonLocality
import SBA5R4CommonOutside
import SBA5R4CompatModel
import SBA5R4CompatOnBridge
import SBA5R4CompatPort
import SBA5R4CompatRim
import SBA5R4CompatShapes
import SBA5R4ConeComplete
import SBA5R4ConePinning
import SBA5R4ConeRadii
import SBA5R4DiskInverse
import SBA5R4Endpoint
import SBA5R4EndpointData
import SBA5R4EndpointFlat
import SBA5R4EndpointGap
import SBA5R4EndpointPin
import SBA5R4EndpointScale
import SBA5R4EndpointSigma
import SBA5R4EndpointWeight
import SBA5R4Final
import SBA5R4GraphStrict
import SBA5R4JunctionInverse
import SBA5R4LiteralOutside
import SBA5R4LocalBounds
import SBA5R4LocalInverseBridge
import SBA5R4LocalPolarCoords
import SBA5R4LocalPolarDeriv
import SBA5R4LocalPortPin
import SBA5R4LocalStrict
import SBA5R4LocalTransition
import SBA5R4ModelCoordinates
import SBA5R4ModelNeighborhood
import SBA5R4OpenBound
import SBA5R4OpenModel
import SBA5R4OutsideDecode
import SBA5R4OutsideRecord
import SBA5R4OutsideStrict
import SBA5R4ParentCompat2
import SBA5R4ParentModels
import SBA5R4ParentOutsideFace
import SBA5R4ParentRawChart
import SBA5R4ParentTransport
import SBA5R4PhaseChartCompat
import SBA5R4PhaseNormal
import SBA5R4PhysicalInverse
import SBA5R4PortModelPoint
import SBA5R4PortRecordBridge
import SBA5R4RawReduction
import SBA5R4ShapeNormal
import SBA5R4ShapeOuter
import SBA5R4ShapePlumbing
import SBA5R4ShapePortCoordinates
import SBA5R4ShapePortGeometry
import SBA5R4ShapePortRep
import SBA5R4ShapeWindows
import SBA5R4Statements
import SBA5R4Terminal
import SBA5R4TransitionExtensions
import SBA5ResidualR2Audit
import SBA5ResidualR2Certified
import SBA5ResidualR2ChildClosed
import SBA5ResidualR2Choice
import SBA5ResidualR2OpenCover
import SBA5ResidualR2Reduction
import SBA5ResidualR2Transport
import SBA5TopologyR2
import SBA5Transport
import SBA5TransportR2
import Lean

/-! The lead's acceptance gate `AcceptStageBaseA5Endpoints` for the worker scope `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_stage_base_assembly`. Compiled in the lead's environment (the
worker's objects last). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`SBA5Assembly, `SBA5AssemblyR2, `SBA5AssemblyR3, `SBA5AtlasTransport, `SBA5Audit, `SBA5AuditR2, `SBA5AuditR3, `SBA5AuditR4, `SBA5AuditR4b, `SBA5AuditR4c, `SBA5AuditR4e, `SBA5AuditR4f, `SBA5AuditR4g, `SBA5AvoidanceR2, `SBA5BaseR2, `SBA5BaseR3, `SBA5BoundaryR2, `SBA5ChildChartsR2, `SBA5ChildInjectivity, `SBA5Gap, `SBA5GapR2, `SBA5GapR3, `SBA5Gluing, `SBA5IncidenceR2, `SBA5Injectivity, `SBA5OpenSeamsR2, `SBA5R3ChartTools, `SBA5R3ChildGeometry, `SBA5R3ChildRaw, `SBA5R3ChildTransport, `SBA5R3Halves, `SBA5R3OuterCompat, `SBA5R3ParentClip, `SBA5R3ParentFacts, `SBA5R3ParentReduction, `SBA5R3RimCompat, `SBA5R3RimFacts, `SBA5R4Assembly, `SBA5R4BoundaryCases, `SBA5R4BoundaryCone, `SBA5R4BoundaryLocal, `SBA5R4BoundaryOutside, `SBA5R4BoundaryReduction, `SBA5R4CanonicalBridge, `SBA5R4CanonicalParams, `SBA5R4CaseCone, `SBA5R4CaseLocal, `SBA5R4CaseOutside, `SBA5R4Certified, `SBA5R4CertifiedCommon, `SBA5R4Close, `SBA5R4Close2, `SBA5R4Close3, `SBA5R4CommonCone, `SBA5R4CommonLocal, `SBA5R4CommonLocality, `SBA5R4CommonOutside, `SBA5R4CompatModel, `SBA5R4CompatOnBridge, `SBA5R4CompatPort, `SBA5R4CompatRim, `SBA5R4CompatShapes, `SBA5R4ConeComplete, `SBA5R4ConePinning, `SBA5R4ConeRadii, `SBA5R4DiskInverse, `SBA5R4Endpoint, `SBA5R4EndpointData, `SBA5R4EndpointFlat, `SBA5R4EndpointGap, `SBA5R4EndpointPin, `SBA5R4EndpointScale, `SBA5R4EndpointSigma, `SBA5R4EndpointWeight, `SBA5R4Final, `SBA5R4GraphStrict, `SBA5R4JunctionInverse, `SBA5R4LiteralOutside, `SBA5R4LocalBounds, `SBA5R4LocalInverseBridge, `SBA5R4LocalPolarCoords, `SBA5R4LocalPolarDeriv, `SBA5R4LocalPortPin, `SBA5R4LocalStrict, `SBA5R4LocalTransition, `SBA5R4ModelCoordinates, `SBA5R4ModelNeighborhood, `SBA5R4OpenBound, `SBA5R4OpenModel, `SBA5R4OutsideDecode, `SBA5R4OutsideRecord, `SBA5R4OutsideStrict, `SBA5R4ParentCompat2, `SBA5R4ParentModels, `SBA5R4ParentOutsideFace, `SBA5R4ParentRawChart, `SBA5R4ParentTransport, `SBA5R4PhaseChartCompat, `SBA5R4PhaseNormal, `SBA5R4PhysicalInverse, `SBA5R4PortModelPoint, `SBA5R4PortRecordBridge, `SBA5R4RawReduction, `SBA5R4ShapeNormal, `SBA5R4ShapeOuter, `SBA5R4ShapePlumbing, `SBA5R4ShapePortCoordinates, `SBA5R4ShapePortGeometry, `SBA5R4ShapePortRep, `SBA5R4ShapeWindows, `SBA5R4Statements, `SBA5R4Terminal, `SBA5R4TransitionExtensions, `SBA5ResidualR2Audit, `SBA5ResidualR2Certified, `SBA5ResidualR2ChildClosed, `SBA5ResidualR2Choice, `SBA5ResidualR2OpenCover, `SBA5ResidualR2Reduction, `SBA5ResidualR2Transport, `SBA5TopologyR2, `SBA5Transport, `SBA5TransportR2]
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
  liftIO <| IO.println "LEAD_ACCEPT_ACCEPTSTAGEBASEA5ENDPOINTS_PASS"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.SBA5.R4.smoothStage_of_A2certified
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

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.SBA5.R4.smoothStage_of_A2certified\t{axs}\tCLOSURE_OK {visited}"
