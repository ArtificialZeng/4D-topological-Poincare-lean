import CapFingerAudit
import CapFingerAuditConsumption
import CapFingerAuditContracts
import CapFingerAuditOwned
import CapFingerCore
import CapFingerFinish
import CapFingerFiniteWalk
import CapFingerIteration
import CapFingerMain
import CapFingerTypes
import CapFingerUpdate
import CapFingerWindow
import OriginalAccumulatedCapFingerIterationTarget
import OriginalAccumulatedCapFingerStepLiteral
import OriginalAccumulatedCapFingerStepTarget
import Lean

/-! The lead's acceptance gate `AcceptCapFingerStep` for the worker scope `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_accumulated_cap_finger_step`. Compiled in the lead's environment (the
worker's objects last). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`CapFingerAudit, `CapFingerAuditConsumption, `CapFingerAuditContracts, `CapFingerAuditOwned, `CapFingerCore, `CapFingerFinish, `CapFingerFiniteWalk, `CapFingerIteration, `CapFingerMain, `CapFingerTypes, `CapFingerUpdate, `CapFingerWindow, `OriginalAccumulatedCapFingerIterationTarget, `OriginalAccumulatedCapFingerStepLiteral, `OriginalAccumulatedCapFingerStepTarget]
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
    unless ci.type == mkConst t do throwError "{p} does not have the frozen type {t}"
    unless names'.contains p do throwError "{p} is not in the worker modules"
    let some idx := env.getModuleIdxFor? t | throwError "Missing target {t}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Target {t} is not from module {m} (found {env.header.moduleNames[idx.toNat]!})"
    let axs ← collectAxioms p
    liftIO <| IO.println s!"ACCEPT\t{p} : {t}\t{axs}"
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
  check `Poincare4D.ActualOriginalAccumulatedCapFingerStep.originalAccumulatedCapFingerStepTarget_holds `Poincare4D.ActualOriginalAccumulatedCapFingerStep.originalAccumulatedCapFingerStepTarget `OriginalAccumulatedCapFingerStepTarget
  check `Poincare4D.ActualOriginalAccumulatedCapFingerStep.originalAccumulatedCapFingerIterationTarget_holds `Poincare4D.ActualOriginalAccumulatedCapFingerStep.originalAccumulatedCapFingerIterationTarget `OriginalAccumulatedCapFingerIterationTarget

  liftIO <| IO.println s!"WORKER_MODULES\t{found}\tCONSTANTS\t{count}"
  liftIO <| IO.println "LEAD_ACCEPT_ACCEPTCAPFINGERSTEP_PASS"
