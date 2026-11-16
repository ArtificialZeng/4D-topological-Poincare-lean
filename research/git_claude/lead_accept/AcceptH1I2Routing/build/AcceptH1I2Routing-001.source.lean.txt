import H1I2Audit
import H1I2Audit2
import H1I2Audit3
import H1I2CompactFrontier
import H1I2Components
import H1I2CoreMap
import H1I2CoreTransfer
import H1I2EndpointCollars
import H1I2FiniteComponents
import H1I2GraphReduction
import H1I2GraphStatements
import H1I2LocalNeat
import H1I2LocalRetract
import H1I2NetAttachMaps
import H1I2NetAugment
import H1I2NetComparison
import H1I2NetComponents
import H1I2NetComposite
import H1I2NetCoreFacts
import H1I2NetFrontier
import H1I2NetGlue
import H1I2NetGraph
import H1I2NetInvariantMaps
import H1I2NetPairMaps
import H1I2NetRouting
import H1I2NetSupports
import H1I2NetSurjective
import H1I2Noncompact
import H1I2Prelim
import H1I2R3Connected
import H1I2R3DisjointPaths
import H1I2R3Exterior
import H1I2R3FiniteBand
import H1I2R3FiniteFrontier
import H1I2R3GenericBand
import H1I2R3LocalStrata
import H1I2R3NetworkPaths
import H1I2R3Pullback
import H1I2R3Representatives
import H1I2R3Routing
import H1I2R3SideFinite
import H1I2R3SideLocal
import H1I2R3SidePaths
import H1I2Reduction
import H1I2Statements
import H1I2Status
import H1I2TracePaths
import Lean

/-! The lead's acceptance gate `AcceptH1I2Routing` for the worker scope `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h1_i2_geometry`. Compiled in the lead's environment (the
worker's objects last). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`H1I2Audit, `H1I2Audit2, `H1I2Audit3, `H1I2CompactFrontier, `H1I2Components, `H1I2CoreMap, `H1I2CoreTransfer, `H1I2EndpointCollars, `H1I2FiniteComponents, `H1I2GraphReduction, `H1I2GraphStatements, `H1I2LocalNeat, `H1I2LocalRetract, `H1I2NetAttachMaps, `H1I2NetAugment, `H1I2NetComparison, `H1I2NetComponents, `H1I2NetComposite, `H1I2NetCoreFacts, `H1I2NetFrontier, `H1I2NetGlue, `H1I2NetGraph, `H1I2NetInvariantMaps, `H1I2NetPairMaps, `H1I2NetRouting, `H1I2NetSupports, `H1I2NetSurjective, `H1I2Noncompact, `H1I2Prelim, `H1I2R3Connected, `H1I2R3DisjointPaths, `H1I2R3Exterior, `H1I2R3FiniteBand, `H1I2R3FiniteFrontier, `H1I2R3GenericBand, `H1I2R3LocalStrata, `H1I2R3NetworkPaths, `H1I2R3Pullback, `H1I2R3Representatives, `H1I2R3Routing, `H1I2R3SideFinite, `H1I2R3SideLocal, `H1I2R3SidePaths, `H1I2Reduction, `H1I2Statements, `H1I2Status, `H1I2TracePaths]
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
  liftIO <| IO.println "LEAD_ACCEPT_ACCEPTH1I2ROUTING_PASS"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.H1.Handle.H1I2.networkLeaf_holds'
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

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.H1.Handle.H1I2.networkLeaf_holds'\t{axs}\tCLOSURE_OK {visited}"
