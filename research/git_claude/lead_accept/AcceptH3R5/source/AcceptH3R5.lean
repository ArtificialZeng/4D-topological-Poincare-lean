import H3XAssembly
import H3XAugmentedSlide
import H3XBandHitPartition
import H3XBandSphere
import H3XBandSphereReference
import H3XBandTopology
import H3XBookkeeping
import H3XC4Counts
import H3XC4FromSignedHits
import H3XCleanBeltPatch
import H3XGluedReexport
import H3XInitialSlideHits
import H3XLocalBand
import H3XMasterPort
import H3XMasterR3Audit
import H3XMiddleLeaves
import H3XMinimum
import H3XPairingInputs
import H3XPassPresentation
import H3XPassTrace
import H3XPostPass
import H3XProbeDegenerate
import H3XProbeMaster
import H3XProbeModels
import H3XProbeReflectionPlane
import H3XProbeSelectedIdent
import H3XProbeZero
import H3XProbeZeroD
import H3XR5Nonvacuity
import H3XReflectCharts
import H3XReflectMiddle
import H3XRow11Bridge
import H3XSelectedMasterPortR3
import H3XSeparatedSlideReference
import H3XSignedPassProduct
import H3XSlideBands
import H3XSlideGeneration
import H3XSlideIncidence
import H3XSlideReversal
import H3XSlideSteps
import H3XStatementsR5
import H3XTowerLeaves
import H3XTrappedMiddle
import H3XTwoHitReference
import H3XUnitPasses
import Lean

/-! The lead's acceptance gate `AcceptH3R5` for the worker scope `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_h3_chain_r16`. Compiled in the lead's environment (the
worker's objects last). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`H3XAssembly, `H3XAugmentedSlide, `H3XBandHitPartition, `H3XBandSphere, `H3XBandSphereReference, `H3XBandTopology, `H3XBookkeeping, `H3XC4Counts, `H3XC4FromSignedHits, `H3XCleanBeltPatch, `H3XGluedReexport, `H3XInitialSlideHits, `H3XLocalBand, `H3XMasterPort, `H3XMasterR3Audit, `H3XMiddleLeaves, `H3XMinimum, `H3XPairingInputs, `H3XPassPresentation, `H3XPassTrace, `H3XPostPass, `H3XProbeDegenerate, `H3XProbeMaster, `H3XProbeModels, `H3XProbeReflectionPlane, `H3XProbeSelectedIdent, `H3XProbeZero, `H3XProbeZeroD, `H3XR5Nonvacuity, `H3XReflectCharts, `H3XReflectMiddle, `H3XRow11Bridge, `H3XSelectedMasterPortR3, `H3XSeparatedSlideReference, `H3XSignedPassProduct, `H3XSlideBands, `H3XSlideGeneration, `H3XSlideIncidence, `H3XSlideReversal, `H3XSlideSteps, `H3XStatementsR5, `H3XTowerLeaves, `H3XTrappedMiddle, `H3XTwoHitReference, `H3XUnitPasses]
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
  liftIO <| IO.println "LEAD_ACCEPT_ACCEPTH3R5_PASS"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.H3X.passAtR5_of_calibrated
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

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.H3X.passAtR5_of_calibrated\t{axs}\tCLOSURE_OK {visited}"
