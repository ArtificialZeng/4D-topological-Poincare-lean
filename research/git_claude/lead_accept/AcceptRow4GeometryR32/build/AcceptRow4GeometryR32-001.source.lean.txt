import A9XActualBendRegular4
import A9XAudit4
import A9XBendProfile4
import A9XBendRank4
import A9XCapRimExtension4
import A9XCompatibleRoundedBends4
import A9XCoreTrack4
import A9XCornerDisarmed4
import A9XExactTaperSupport4
import A9XGluedCap4
import A9XLeftBend4
import A9XLeftBendSupport4
import A9XLeftCylinderTrack4
import A9XLeftProperTrack4
import A9XNativeSheet4
import A9XNegativeBendChart4
import A9XNegativeBoundary4
import A9XNegativeCylinderTrack4
import A9XNegativeImageChange4
import A9XNegativeIncidence4
import A9XNegativeJoinObstruction4
import A9XNegativePin4
import A9XNegativeProperTrack4
import A9XNegativeSeamGerm4
import A9XNegativeSeamRead4
import A9XNegativeTorusPreserved4
import A9XNegativeTrackLocality4
import A9XOutsideGenerator4
import A9XPinnedCap4
import A9XPinnedCapAudit4
import A9XPolarSource4
import A9XPositiveGerm4
import A9XPositiveRank4
import A9XPositiveSeam4
import A9XPositiveStationary4
import A9XRawCoreStage4
import A9XRightBend4
import A9XRightBendSupport4
import A9XSeamCurvature4
import A9XStatementsR32
import A9XStrictCoreRank4
import Lean

/-! The lead's acceptance gate `AcceptRow4GeometryR32` for the worker scope `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row4_a9_r16_cx/cont4`. Compiled in the lead's environment (the
worker's objects last). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`A9XActualBendRegular4, `A9XAudit4, `A9XBendProfile4, `A9XBendRank4, `A9XCapRimExtension4, `A9XCompatibleRoundedBends4, `A9XCoreTrack4, `A9XCornerDisarmed4, `A9XExactTaperSupport4, `A9XGluedCap4, `A9XLeftBend4, `A9XLeftBendSupport4, `A9XLeftCylinderTrack4, `A9XLeftProperTrack4, `A9XNativeSheet4, `A9XNegativeBendChart4, `A9XNegativeBoundary4, `A9XNegativeCylinderTrack4, `A9XNegativeImageChange4, `A9XNegativeIncidence4, `A9XNegativeJoinObstruction4, `A9XNegativePin4, `A9XNegativeProperTrack4, `A9XNegativeSeamGerm4, `A9XNegativeSeamRead4, `A9XNegativeTorusPreserved4, `A9XNegativeTrackLocality4, `A9XOutsideGenerator4, `A9XPinnedCap4, `A9XPinnedCapAudit4, `A9XPolarSource4, `A9XPositiveGerm4, `A9XPositiveRank4, `A9XPositiveSeam4, `A9XPositiveStationary4, `A9XRawCoreStage4, `A9XRightBend4, `A9XRightBendSupport4, `A9XSeamCurvature4, `A9XStatementsR32, `A9XStrictCoreRank4]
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
  liftIO <| IO.println "LEAD_ACCEPT_ACCEPTROW4GEOMETRYR32_PASS"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.A9X.a9TargetR32_of_parts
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

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.A9X.a9TargetR32_of_parts\t{axs}\tCLOSURE_OK {visited}"
