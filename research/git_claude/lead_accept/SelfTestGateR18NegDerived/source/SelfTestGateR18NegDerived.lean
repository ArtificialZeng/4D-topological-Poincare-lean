import ToyWork
import Lean

/-! The lead's acceptance gate `SelfTestGateR18NegDerived` for the worker scope `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/tools/selftest_gate/work`. Compiled in the lead's environment (the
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

  unless names'.contains `toy_wrong do throwError "toy_wrong is not in the worker modules"
  unless names'.contains `toy_h1_holds do throwError "toy_h1_holds is not in the worker modules"
  unless names'.contains `toy_t1 do throwError "toy_t1 is not in the worker modules"
  liftIO <| IO.println s!"WORKER_MODULES\t{found}\tCONSTANTS\t{count}"

open Lean Elab Command in
run_cmd do
  -- `toy_wrong` must have exactly the type of the accepted `toy_master` with its one hypothesis of type `ToyH1` removed
  let env := (← getEnv).setExporting false
  let some cp := env.find? `toy_wrong | throwError "missing toy_wrong"
  let some cs := env.find? `toy_master | throwError "missing toy_master"
  unless cp.levelParams.length == cs.levelParams.length do throwError "DROP-HYP toy_wrong: universe parameter count differs from toy_master"
  let sty := cs.type.instantiateLevelParams cs.levelParams (cp.levelParams.map Level.param)
  let mut binders : Array (Name × Expr × BinderInfo) := #[]
  let mut body := sty
  let mut go := true
  while go do
    match body with
    | .forallE bn d b bi => binders := binders.push (bn, d, bi); body := b
    | _ => go := false
  let n := binders.size
  let idxs := (List.range n).filter fun i => (binders[i]!).2.1.isConstOf `ToyH1
  unless idxs.length == 1 do throwError "DROP-HYP toy_wrong: toy_master has {idxs.length} hypotheses of type ToyH1, expected exactly one"
  let i := idxs[0]!
  if body.hasLooseBVar (n - i - 1) then throwError "DROP-HYP toy_wrong: the conclusion of toy_master depends on the hypothesis"
  let mut acc := body.lowerLooseBVars (n - i) 1
  for k in [0:n] do
    let j := n - 1 - k
    if j == i then continue
    let (bn, d, bi) := binders[j]!
    if j > i then
      if d.hasLooseBVar (j - i - 1) then throwError "DROP-HYP toy_wrong: a later hypothesis of toy_master depends on the removed one"
      acc := Expr.forallE bn (d.lowerLooseBVars (j - i) 1) acc bi
    else
      acc := Expr.forallE bn d acc bi
  unless cp.type == acc do throwError "DROP-HYP FAILED: toy_wrong does not have the type of toy_master with the hypothesis ToyH1 removed"
  liftIO <| IO.println s!"DERIVED_TYPE_OK\ttoy_wrong : the type of toy_master with its hypothesis ToyH1 (binder {i + 1} of {n}) removed"

open Lean Elab Command in
run_cmd do
  -- `toy_h1_holds` must have exactly the type of the accepted `toy_src` with its last two conjuncts `C ∧ (X → Y → Z)` replaced by `Z`
  let env := (← getEnv).setExporting false
  let some cp := env.find? `toy_h1_holds | throwError "missing toy_h1_holds"
  let some cs := env.find? `toy_src | throwError "missing toy_src"
  unless cp.levelParams.length == cs.levelParams.length do throwError "REPLACE-TAIL toy_h1_holds: universe parameter count differs from toy_src"
  let sty := cs.type.instantiateLevelParams cs.levelParams (cp.levelParams.map Level.param)
  let tail? (e : Expr) : Option Expr :=
    match e with
    | .app (.app (.const ``And _) _) (.forallE _ _ (.forallE _ _ z _) _) =>
      if z.hasLooseBVar 0 || z.hasLooseBVar 1 then none else some (z.lowerLooseBVars 2 2)
    | _ => none
  let some node := sty.find? (fun e => (tail? e).isSome) | throwError "REPLACE-TAIL toy_h1_holds: toy_src has no conjunct of the shape C ∧ (X → Y → Z)"
  let some z := tail? node | throwError "REPLACE-TAIL toy_h1_holds: unreachable"
  let some zn := z.getAppFn.constName? | throwError "REPLACE-TAIL toy_h1_holds: the last conjunct of toy_src is not an application of a constant"
  unless (`ToyZ : Name).isSuffixOf zn do throwError "REPLACE-TAIL toy_h1_holds: the last conjunct of toy_src concludes {zn}, expected a constant named ToyZ"
  let newTy := sty.replace (fun e => if e == node then tail? e else none)
  if (newTy.find? (fun e => (tail? e).isSome)).isSome then throwError "REPLACE-TAIL toy_h1_holds: toy_src has more than one conjunct of that shape"
  unless cp.type == newTy do throwError "REPLACE-TAIL FAILED: toy_h1_holds does not have the type of toy_src with its last two conjuncts replaced"
  liftIO <| IO.println s!"DERIVED_TYPE_OK\ttoy_h1_holds : the type of toy_src with its last two conjuncts C ∧ (X → Y → Z) replaced by Z, an application of {zn}"

open Lean Elab Command in
run_cmd do
  -- `toy_t1` must have exactly the type of the accepted `toy_src` with its last two conjuncts `C ∧ (X → Y → Z)` replaced by `Z`
  let env := (← getEnv).setExporting false
  let some cp := env.find? `toy_t1 | throwError "missing toy_t1"
  let some cs := env.find? `toy_src | throwError "missing toy_src"
  unless cp.levelParams.length == cs.levelParams.length do throwError "REPLACE-TAIL toy_t1: universe parameter count differs from toy_src"
  let sty := cs.type.instantiateLevelParams cs.levelParams (cp.levelParams.map Level.param)
  let tail? (e : Expr) : Option Expr :=
    match e with
    | .app (.app (.const ``And _) _) (.forallE _ _ (.forallE _ _ z _) _) =>
      if z.hasLooseBVar 0 || z.hasLooseBVar 1 then none else some (z.lowerLooseBVars 2 2)
    | _ => none
  let some node := sty.find? (fun e => (tail? e).isSome) | throwError "REPLACE-TAIL toy_t1: toy_src has no conjunct of the shape C ∧ (X → Y → Z)"
  let some z := tail? node | throwError "REPLACE-TAIL toy_t1: unreachable"
  let some zn := z.getAppFn.constName? | throwError "REPLACE-TAIL toy_t1: the last conjunct of toy_src is not an application of a constant"
  unless (`ToyC : Name).isSuffixOf zn do throwError "REPLACE-TAIL toy_t1: the last conjunct of toy_src concludes {zn}, expected a constant named ToyC"
  let newTy := sty.replace (fun e => if e == node then tail? e else none)
  if (newTy.find? (fun e => (tail? e).isSome)).isSome then throwError "REPLACE-TAIL toy_t1: toy_src has more than one conjunct of that shape"
  unless cp.type == newTy do throwError "REPLACE-TAIL FAILED: toy_t1 does not have the type of toy_src with its last two conjuncts replaced"
  liftIO <| IO.println s!"DERIVED_TYPE_OK\ttoy_t1 : the type of toy_src with its last two conjuncts C ∧ (X → Y → Z) replaced by Z, an application of {zn}"

open Lean Elab Command in
run_cmd do
  -- ONE shared constant-closure walk over the LOADED environment, rooted at every constant of the worker's modules
  -- and every listed proof. `collectAxioms` (Lean 4.35) reads axiom lists stored in the imported objects and skips
  -- unknown constants; this walk reads the constants themselves.
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`ToyWork]
  let mut todo : Array Name := #[`toy_h1_holds, `toy_wrong, `toy_h1_holds, `toy_t1]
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
  liftIO <| IO.println "LEAD_GATE_LAST_COMMAND_OK"
