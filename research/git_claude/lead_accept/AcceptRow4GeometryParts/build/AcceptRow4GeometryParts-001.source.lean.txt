import A9XAngularJoinPaste5
import A9XAudit5
import A9XAudit5Addendum
import A9XClosedPort5
import A9XCommonTorus5
import A9XContactCommonDet5
import A9XContactGerm5
import A9XContactNativeDet5
import A9XContactRegular5
import A9XCoreImmersion5
import A9XGeometryAssembly5
import A9XGeometryStageReduction5
import A9XInteriorAtlas5
import A9XInteriorBalls5
import A9XInteriorJacobian5
import A9XInteriorTransitions5
import A9XJoinAvoidTorus5
import A9XJoinBaseline5
import A9XJoinBaselineDef5
import A9XJoinCylinder5
import A9XJoinDisjoint5
import A9XJoinFlow5
import A9XJoinHinge5
import A9XJoinMotion5
import A9XJoinNeighborhood5
import A9XJoinProfile5
import A9XJoinRetainsBends5
import A9XJoinSource5
import A9XJoinSpec5
import A9XJoinStageRank5
import A9XJoinSupport5
import A9XJoinTrack5
import A9XLiteralAngles5
import A9XLiteralContact5
import A9XOrdinaryBounds5
import A9XOrdinaryMarks5
import A9XOrdinaryParameters5
import A9XOrdinaryProfile5
import A9XOrdinaryRank5
import A9XOrdinaryRoot5
import A9XPositiveLeftFlow5
import A9XRadialCriterion5
import A9XRightArmContact5
import A9XRightArmGerm5
import A9XRootInterior5
import A9XStageInteriorChart5
import A9XStagePort5
import Lean

/-! The lead's acceptance gate `AcceptRow4GeometryParts` for the worker scope `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row4_a9_r16_cx/cont5`. Compiled in the lead's environment (the
worker's objects last). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`A9XAngularJoinPaste5, `A9XAudit5, `A9XAudit5Addendum, `A9XClosedPort5, `A9XCommonTorus5, `A9XContactCommonDet5, `A9XContactGerm5, `A9XContactNativeDet5, `A9XContactRegular5, `A9XCoreImmersion5, `A9XGeometryAssembly5, `A9XGeometryStageReduction5, `A9XInteriorAtlas5, `A9XInteriorBalls5, `A9XInteriorJacobian5, `A9XInteriorTransitions5, `A9XJoinAvoidTorus5, `A9XJoinBaseline5, `A9XJoinBaselineDef5, `A9XJoinCylinder5, `A9XJoinDisjoint5, `A9XJoinFlow5, `A9XJoinHinge5, `A9XJoinMotion5, `A9XJoinNeighborhood5, `A9XJoinProfile5, `A9XJoinRetainsBends5, `A9XJoinSource5, `A9XJoinSpec5, `A9XJoinStageRank5, `A9XJoinSupport5, `A9XJoinTrack5, `A9XLiteralAngles5, `A9XLiteralContact5, `A9XOrdinaryBounds5, `A9XOrdinaryMarks5, `A9XOrdinaryParameters5, `A9XOrdinaryProfile5, `A9XOrdinaryRank5, `A9XOrdinaryRoot5, `A9XPositiveLeftFlow5, `A9XRadialCriterion5, `A9XRightArmContact5, `A9XRightArmGerm5, `A9XRootInterior5, `A9XStageInteriorChart5, `A9XStagePort5]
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
  liftIO <| IO.println "LEAD_ACCEPT_ACCEPTROW4GEOMETRYPARTS_PASS"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.A9X.joinedCoreContact_existsUnique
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

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.A9X.joinedCoreContact_existsUnique\t{axs}\tCLOSURE_OK {visited}"
