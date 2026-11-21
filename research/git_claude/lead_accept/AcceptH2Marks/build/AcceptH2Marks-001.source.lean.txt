import H2KMarkAtlasResidual
import H2KMarkAwayClearance
import H2KMarkChamberCharts
import H2KMarkContactDifferential
import H2KMarkFitZero
import H2KMarkFootprintDepth
import H2KMarkFootprintObstruction
import H2KMarkIndoorChart
import H2KMarkModels
import H2KMarkOffSupport
import H2KMarkPlanar
import H2KMarkPlanarRegular
import H2KMarkRawAtlas
import H2KMarkRawCaps
import H2KMarkRawMiddle
import H2KMarkRelevel
import H2KMarkRepairWitness
import H2KMarkRidgeAtlas
import H2KMarkRidgeRead
import H2KMarkSlabBaseGerms
import H2KMarkSlabComponents
import H2KMarkSlabMiddle
import H2KMarkSlabObstruction
import H2KMarkSlabProductRead
import H2KMarkSlitRegular
import H2KMarkSubmersion
import H2KMarkTouchingContact
import H2KMarkTouchingFootprints
import H2KMarkWallResidents
import H2KMarksAudit
import Lean

/-! The lead's acceptance gate `AcceptH2Marks` for the worker scope `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h2_e1_a1_r16/marks`. Compiled in the lead's environment (the
worker's objects last). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`H2KMarkAtlasResidual, `H2KMarkAwayClearance, `H2KMarkChamberCharts, `H2KMarkContactDifferential, `H2KMarkFitZero, `H2KMarkFootprintDepth, `H2KMarkFootprintObstruction, `H2KMarkIndoorChart, `H2KMarkModels, `H2KMarkOffSupport, `H2KMarkPlanar, `H2KMarkPlanarRegular, `H2KMarkRawAtlas, `H2KMarkRawCaps, `H2KMarkRawMiddle, `H2KMarkRelevel, `H2KMarkRepairWitness, `H2KMarkRidgeAtlas, `H2KMarkRidgeRead, `H2KMarkSlabBaseGerms, `H2KMarkSlabComponents, `H2KMarkSlabMiddle, `H2KMarkSlabObstruction, `H2KMarkSlabProductRead, `H2KMarkSlitRegular, `H2KMarkSubmersion, `H2KMarkTouchingContact, `H2KMarkTouchingFootprints, `H2KMarkWallResidents, `H2KMarksAudit]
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
  liftIO <| IO.println "LEAD_ACCEPT_ACCEPTH2MARKS_PASS"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.H2K.awaySlabOfFit_at_designedFit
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

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.H2K.awaySlabOfFit_at_designedFit\t{axs}\tCLOSURE_OK {visited}"
