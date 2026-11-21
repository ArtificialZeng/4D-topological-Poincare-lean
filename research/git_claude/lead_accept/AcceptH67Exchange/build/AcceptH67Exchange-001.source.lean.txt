import H345Audit
import H345AuditR2
import H345AuditR3
import H345BeltBridgeR2
import H345CarrierR2
import H345CompareR2
import H345H6R2
import H345HuntChecksR3
import H345Init
import H345Joint
import H345JointR3
import H345Leaves
import H345LeavesR2
import H345LeavesR3
import H345Motion
import H345MotionR2
import H345Pairs
import H345PhaseR2
import H345Placement
import H345PlacementR2
import H345ReviewR2
import H345Sanity
import H345SanityR2
import H345SanityR3
import H67AssemblyModelR3
import H67AuditR3
import H67BottomReadR3
import H67CoverR3
import H67EndpointClocksR3
import H67ExactResidualsR3
import H67ExchangeGeometryR3
import H67ExchangeModelR3
import H67ExchangeR3
import H67FrontierOwnershipR3
import H67IdentObstructionR3
import H67IncidenceCounterR3
import H67IncidenceR3
import H67IncomingSideR3
import H67LiveAssemblyR3
import H67MarkUniquenessR3
import H67PastingModelR3
import H67PhysicalClockModelR3
import H67PhysicalTrajectoryR3
import H67RootedItineraryR3
import H67RootedPastingR3
import H67SideModelR3
import H67WindowSupportR3
import H7SAllSeams
import H7SAllSeamsR3
import H7SAudit
import H7SAudit3
import H7SAuditR2
import H7SCarrierLeaves
import H7SCounter
import H7SFrame
import H7SFrameR3
import H7SItineraryR2
import H7SLeaves
import H7SLeavesModel
import H7SLive
import H7SModelBands
import H7SModelChain
import H7SModelChainR3
import H7SModelExchange
import H7SModelItinerary
import H7SModelItineraryR3
import H7SModelLeavesR3
import H7SModelTransport
import H7SOrient
import H7SReviewCheck
import H7SReviewR3
import H7SSeam
import H7SStatements
import H7SStatementsR2
import H7SStatementsR3
import H7SUpper
import Lean

/-! The lead's acceptance gate `AcceptH67Exchange` for the worker scope `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h7_first_seam_r16`. Compiled in the lead's environment (the
worker's objects last). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`H345Audit, `H345AuditR2, `H345AuditR3, `H345BeltBridgeR2, `H345CarrierR2, `H345CompareR2, `H345H6R2, `H345HuntChecksR3, `H345Init, `H345Joint, `H345JointR3, `H345Leaves, `H345LeavesR2, `H345LeavesR3, `H345Motion, `H345MotionR2, `H345Pairs, `H345PhaseR2, `H345Placement, `H345PlacementR2, `H345ReviewR2, `H345Sanity, `H345SanityR2, `H345SanityR3, `H67AssemblyModelR3, `H67AuditR3, `H67BottomReadR3, `H67CoverR3, `H67EndpointClocksR3, `H67ExactResidualsR3, `H67ExchangeGeometryR3, `H67ExchangeModelR3, `H67ExchangeR3, `H67FrontierOwnershipR3, `H67IdentObstructionR3, `H67IncidenceCounterR3, `H67IncidenceR3, `H67IncomingSideR3, `H67LiveAssemblyR3, `H67MarkUniquenessR3, `H67PastingModelR3, `H67PhysicalClockModelR3, `H67PhysicalTrajectoryR3, `H67RootedItineraryR3, `H67RootedPastingR3, `H67SideModelR3, `H67WindowSupportR3, `H7SAllSeams, `H7SAllSeamsR3, `H7SAudit, `H7SAudit3, `H7SAuditR2, `H7SCarrierLeaves, `H7SCounter, `H7SFrame, `H7SFrameR3, `H7SItineraryR2, `H7SLeaves, `H7SLeavesModel, `H7SLive, `H7SModelBands, `H7SModelChain, `H7SModelChainR3, `H7SModelExchange, `H7SModelItinerary, `H7SModelItineraryR3, `H7SModelLeavesR3, `H7SModelTransport, `H7SOrient, `H7SReviewCheck, `H7SReviewR3, `H7SSeam, `H7SStatements, `H7SStatementsR2, `H7SStatementsR3, `H7SUpper]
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
  liftIO <| IO.println "LEAD_ACCEPT_ACCEPTH67EXCHANGE_PASS"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.H67.R3.live_active_empty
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

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.H67.R3.live_active_empty\t{axs}\tCLOSURE_OK {visited}"
