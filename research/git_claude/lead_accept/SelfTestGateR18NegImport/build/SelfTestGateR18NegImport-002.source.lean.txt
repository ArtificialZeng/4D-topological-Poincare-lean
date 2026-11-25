import ToyWork
import Lean

/-! The lead's acceptance gate `SelfTestGateR18NegImport` for the worker scope `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/tools/selftest_gate/work`. Compiled in the lead's environment (the
worker's objects first). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. The last
command walks the constant closure of the loaded environment once (see `mkgate.py`). -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`ToyWork]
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
    liftIO <| IO.println s!"CONSUMES_OK\t{a} uses {b}"
  check `toy_h1_holds `ToyH1 `ToyBase


  liftIO <| IO.println s!"WORKER_MODULES\t{found}\tCONSTANTS\t{count}"

open Lean Elab Command in
run_cmd do
  -- import closures are read from the import lists stored in the LOADED objects
  let env ← getEnv
  for (m, r) in (#[(`ToyBase, `ToyWork)] : Array (Name × Name)) do
    let mut seen : Std.HashSet Name := {}
    let mut todo : Array Name := #[r]
    while !todo.isEmpty do
      let x := todo.back!
      todo := todo.pop
      if seen.contains x then continue
      seen := seen.insert x
      let some i := env.getModuleIdx? x | throwError "NOT-IMPORTED-BY: module {x} (reached from {r}) is not loaded"
      for imp in env.header.moduleData[i.toNat]!.imports do
        unless seen.contains imp.module do todo := todo.push imp.module
    if seen.contains m then throwError "NOT-IMPORTED-BY FAILED: {m} is in the import closure of {r}"
    liftIO <| IO.println s!"NOT_IMPORTED_OK\t{m} is outside the import closure of {r} ({seen.size} modules)"

open Lean Elab Command in
run_cmd do
  -- ONE shared constant-closure walk over the LOADED environment, rooted at every constant of the worker's modules
  -- and every listed proof. `collectAxioms` (Lean 4.35) reads axiom lists stored in the imported objects and skips
  -- unknown constants; this walk reads the constants themselves.
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`ToyWork]
  let mut todo : Array Name := #[`toy_h1_holds]
  let listedCount := todo.size
  for i in [0:env.header.moduleNames.size] do
    if workerMods.contains env.header.moduleNames[i]! then
      todo := todo ++ env.header.moduleData[i]!.constNames
  let rootCount := todo.size
  let mut seen : Std.HashSet Name := {}
  let mut visited := 0
  let mut axioms : Array Name := #[]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    visited := visited + 1
    let some info := env.find? c | throwError "UNKNOWN CONSTANT {c} in the closure of the worker modules and listed proofs"
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial {c} in the closure of the worker modules and listed proofs"
    let mut next := info.type.getUsedConstants
    match info with
    | .axiomInfo _ => axioms := axioms.push c
    | .thmInfo v => next := next ++ v.value.getUsedConstants
    | .defnInfo v => next := next ++ v.value.getUsedConstants
    | .opaqueInfo v => next := next ++ v.value.getUsedConstants
    | .inductInfo v => next := next ++ v.ctors.toArray
    | _ => pure ()
    for d in next do
      unless seen.contains d do todo := todo.push d
  unless axioms.all allowed.contains do throwError "Nonstandard axioms in the loaded closure: {axioms}"
  liftIO <| IO.println s!"SHARED_CLOSURE_OK\t{visited} constants reached from {rootCount} roots ({listedCount} listed); axioms met: {axioms}"
  if (← get).messages.hasErrors then throwError "an earlier check of this gate failed: no PASS line"
  liftIO <| IO.println "LEAD_ACCEPT_SELFTESTGATER18NEGIMPORT_PASS"
