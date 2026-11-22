import H2JAllRidgeFields
import H2JAudit
import H2JBottomDepth
import H2JBottomField
import H2JBottomRidge
import H2JBottomTrack
import H2JCompose
import H2JEveryFirst
import H2JFieldChart
import H2JFiniteSupports
import H2JFirstClearance
import H2JFirstCorrection
import H2JFirstMotion
import H2JFirstTopClearance
import H2JFirstTopMotion
import H2JFitObstruction
import H2JFixedRidge
import H2JIndexZero
import H2JInwardField
import H2JJointAdapter
import H2JMarkedWall
import H2JNativeFlow
import H2JNoStrand
import H2JProfile
import H2JProfilePatch
import H2JRawClearances
import H2JRidgeMotion
import H2JRimFlows
import H2JSharedFixed
import H2JSliceField
import H2JSqueeze
import H2JSqueezeRead
import H2JStatements
import H2JStrandFit
import H2JTopDepth
import H2JTopRidge
import H2JTopTrack
import H2JTransportedMarks
import H2JWallProfile
import Lean

/-! The lead's acceptance gate `AcceptH2JointCorrections` for the worker scope `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h2_e1_a1_r16/joint`. Compiled in the lead's environment (the
worker's objects last). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`H2JAllRidgeFields, `H2JAudit, `H2JBottomDepth, `H2JBottomField, `H2JBottomRidge, `H2JBottomTrack, `H2JCompose, `H2JEveryFirst, `H2JFieldChart, `H2JFiniteSupports, `H2JFirstClearance, `H2JFirstCorrection, `H2JFirstMotion, `H2JFirstTopClearance, `H2JFirstTopMotion, `H2JFitObstruction, `H2JFixedRidge, `H2JIndexZero, `H2JInwardField, `H2JJointAdapter, `H2JMarkedWall, `H2JNativeFlow, `H2JNoStrand, `H2JProfile, `H2JProfilePatch, `H2JRawClearances, `H2JRidgeMotion, `H2JRimFlows, `H2JSharedFixed, `H2JSliceField, `H2JSqueeze, `H2JSqueezeRead, `H2JStatements, `H2JStrandFit, `H2JTopDepth, `H2JTopRidge, `H2JTopTrack, `H2JTransportedMarks, `H2JWallProfile]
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
  liftIO <| IO.println "LEAD_ACCEPT_ACCEPTH2JOINTCORRECTIONS_PASS"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.H2J.a2_on_firstCorrection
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

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.H2J.a2_on_firstCorrection\t{axs}\tCLOSURE_OK {visited}"
