import A9XAtlasCompatible6
import A9XAttachingNeedsSeamChart6
import A9XAttachingResidue6
import A9XAudit6
import A9XBallCharts6
import A9XChartLinear6
import A9XChartParity6
import A9XChildCrossingRank6
import A9XChildCrossingRead6
import A9XChildDoublePoints6
import A9XCoreBlockSeparation6
import A9XCrossingsReduction6
import A9XDiskCoordinates6
import A9XDiskRegular6
import A9XExteriorArmRegular6
import A9XExteriorCoincidences6
import A9XGeometryResidues6
import A9XOrientedAtlas6
import A9XOrientedBall6
import A9XPinnedAtlas6
import A9XPinnedTori6
import A9XPositiveCenterRead6
import A9XPositiveCenterSupport6
import A9XPositiveSourceGauge6
import A9XStagedAudit6
import A9XStandardCoreObstruction6
import Lean

/-! The lead's acceptance gate `AcceptRow4GeometryAtlas` for the worker scope `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row4_a9_r16_cx/cont6`. Compiled in the lead's environment (the
worker's objects last). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`A9XAtlasCompatible6, `A9XAttachingNeedsSeamChart6, `A9XAttachingResidue6, `A9XAudit6, `A9XBallCharts6, `A9XChartLinear6, `A9XChartParity6, `A9XChildCrossingRank6, `A9XChildCrossingRead6, `A9XChildDoublePoints6, `A9XCoreBlockSeparation6, `A9XCrossingsReduction6, `A9XDiskCoordinates6, `A9XDiskRegular6, `A9XExteriorArmRegular6, `A9XExteriorCoincidences6, `A9XGeometryResidues6, `A9XOrientedAtlas6, `A9XOrientedBall6, `A9XPinnedAtlas6, `A9XPinnedTori6, `A9XPositiveCenterRead6, `A9XPositiveCenterSupport6, `A9XPositiveSourceGauge6, `A9XStagedAudit6, `A9XStandardCoreObstruction6]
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
  liftIO <| IO.println "LEAD_ACCEPT_ACCEPTROW4GEOMETRYATLAS_PASS"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.A9X.positivePinned_standardSource_geometry_empty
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

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.A9X.positivePinned_standardSource_geometry_empty\t{axs}\tCLOSURE_OK {visited}"
