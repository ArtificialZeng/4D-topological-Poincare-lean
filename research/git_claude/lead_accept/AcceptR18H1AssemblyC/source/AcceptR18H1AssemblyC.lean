import H1AAssembly
import Lean

/-! The lead's acceptance gate `AcceptR18H1AssemblyC` for the worker scope `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r18_h1_asm_c/u1`. Compiled in the lead's environment (the
worker's objects first). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. The last
command walks the constant closure of the loaded environment once (see `mkgate.py`). -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`H1AAssembly]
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
  check `Poincare4D.H1A.ownH1LeavesR22_holds `Poincare4D.H345.OwnH1LeavesR22 `H345Leaves

  unless names'.contains `Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed do throwError "Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed is not in the worker modules"
  unless names'.contains `Poincare4D.H1A.exists_anchored_h1Target do throwError "Poincare4D.H1A.exists_anchored_h1Target is not in the worker modules"
  liftIO <| IO.println s!"WORKER_MODULES\t{found}\tCONSTANTS\t{count}"

open Lean Elab Command in
run_cmd do
  -- `Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed` must have exactly the type of the accepted `Poincare4D.H345.poincare_of_all_named_leaves_R4` with its one hypothesis of type `Poincare4D.H345.OwnH1LeavesR22` removed
  let env := (← getEnv).setExporting false
  let some cp := env.find? `Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed | throwError "missing Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed"
  let some cs := env.find? `Poincare4D.H345.poincare_of_all_named_leaves_R4 | throwError "missing Poincare4D.H345.poincare_of_all_named_leaves_R4"
  unless cp.levelParams.length == cs.levelParams.length do throwError "DROP-HYP Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed: universe parameter count differs from Poincare4D.H345.poincare_of_all_named_leaves_R4"
  let sty := cs.type.instantiateLevelParams cs.levelParams (cp.levelParams.map Level.param)
  let mut binders : Array (Name × Expr × BinderInfo) := #[]
  let mut body := sty
  let mut go := true
  while go do
    match body with
    | .forallE bn d b bi => binders := binders.push (bn, d, bi); body := b
    | _ => go := false
  let n := binders.size
  let idxs := (List.range n).filter fun i => (binders[i]!).2.1.isConstOf `Poincare4D.H345.OwnH1LeavesR22
  unless idxs.length == 1 do throwError "DROP-HYP Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed: Poincare4D.H345.poincare_of_all_named_leaves_R4 has {idxs.length} hypotheses of type Poincare4D.H345.OwnH1LeavesR22, expected exactly one"
  let i := idxs[0]!
  if body.hasLooseBVar (n - i - 1) then throwError "DROP-HYP Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed: the conclusion of Poincare4D.H345.poincare_of_all_named_leaves_R4 depends on the hypothesis"
  let mut acc := body.lowerLooseBVars (n - i) 1
  for k in [0:n] do
    let j := n - 1 - k
    if j == i then continue
    let (bn, d, bi) := binders[j]!
    if j > i then
      if d.hasLooseBVar (j - i - 1) then throwError "DROP-HYP Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed: a later hypothesis of Poincare4D.H345.poincare_of_all_named_leaves_R4 depends on the removed one"
      acc := Expr.forallE bn (d.lowerLooseBVars (j - i) 1) acc bi
    else
      acc := Expr.forallE bn d acc bi
  unless cp.type == acc do throwError "DROP-HYP FAILED: Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed does not have the type of Poincare4D.H345.poincare_of_all_named_leaves_R4 with the hypothesis Poincare4D.H345.OwnH1LeavesR22 removed"
  liftIO <| IO.println s!"DERIVED_TYPE_OK\tPoincare4D.H1A.poincare_of_named_leaves_R4_h1_closed : the type of Poincare4D.H345.poincare_of_all_named_leaves_R4 with its hypothesis Poincare4D.H345.OwnH1LeavesR22 (binder {i + 1} of {n}) removed"

open Lean Elab Command in
run_cmd do
  -- `Poincare4D.H1A.exists_anchored_h1Target` must have exactly the type of the accepted `Poincare4D.H1.Handle.I4V.exists_anchored_i4_closed` with its last two conjuncts `C ∧ (X → Y → Z)` replaced by `Z`
  let env := (← getEnv).setExporting false
  let some cp := env.find? `Poincare4D.H1A.exists_anchored_h1Target | throwError "missing Poincare4D.H1A.exists_anchored_h1Target"
  let some cs := env.find? `Poincare4D.H1.Handle.I4V.exists_anchored_i4_closed | throwError "missing Poincare4D.H1.Handle.I4V.exists_anchored_i4_closed"
  unless cp.levelParams.length == cs.levelParams.length do throwError "REPLACE-TAIL Poincare4D.H1A.exists_anchored_h1Target: universe parameter count differs from Poincare4D.H1.Handle.I4V.exists_anchored_i4_closed"
  let sty := cs.type.instantiateLevelParams cs.levelParams (cp.levelParams.map Level.param)
  let tail? (e : Expr) : Option Expr :=
    match e with
    | .app (.app (.const ``And _) _) (.forallE _ _ (.forallE _ _ z _) _) =>
      if z.hasLooseBVar 0 || z.hasLooseBVar 1 then none else some (z.lowerLooseBVars 2 2)
    | _ => none
  let some node := sty.find? (fun e => (tail? e).isSome) | throwError "REPLACE-TAIL Poincare4D.H1A.exists_anchored_h1Target: Poincare4D.H1.Handle.I4V.exists_anchored_i4_closed has no conjunct of the shape C ∧ (X → Y → Z)"
  let some z := tail? node | throwError "REPLACE-TAIL Poincare4D.H1A.exists_anchored_h1Target: unreachable"
  let some zn := z.getAppFn.constName? | throwError "REPLACE-TAIL Poincare4D.H1A.exists_anchored_h1Target: the last conjunct of Poincare4D.H1.Handle.I4V.exists_anchored_i4_closed is not an application of a constant"
  unless (`H1Target : Name).isSuffixOf zn do throwError "REPLACE-TAIL Poincare4D.H1A.exists_anchored_h1Target: the last conjunct of Poincare4D.H1.Handle.I4V.exists_anchored_i4_closed concludes {zn}, expected a constant named H1Target"
  let newTy := sty.replace (fun e => if e == node then tail? e else none)
  if (newTy.find? (fun e => (tail? e).isSome)).isSome then throwError "REPLACE-TAIL Poincare4D.H1A.exists_anchored_h1Target: Poincare4D.H1.Handle.I4V.exists_anchored_i4_closed has more than one conjunct of that shape"
  unless cp.type == newTy do throwError "REPLACE-TAIL FAILED: Poincare4D.H1A.exists_anchored_h1Target does not have the type of Poincare4D.H1.Handle.I4V.exists_anchored_i4_closed with its last two conjuncts replaced"
  liftIO <| IO.println s!"DERIVED_TYPE_OK\tPoincare4D.H1A.exists_anchored_h1Target : the type of Poincare4D.H1.Handle.I4V.exists_anchored_i4_closed with its last two conjuncts C ∧ (X → Y → Z) replaced by Z, an application of {zn}"

open Lean Elab Command in
run_cmd do
  -- ONE shared constant-closure walk over the LOADED environment, rooted at every constant of the worker's modules
  -- and every listed proof. `collectAxioms` (Lean 4.35) reads axiom lists stored in the imported objects and skips
  -- unknown constants; this walk reads the constants themselves.
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`H1AAssembly]
  let mut todo : Array Name := #[`Poincare4D.H1A.ownH1LeavesR22_holds, `Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed, `Poincare4D.H1A.exists_anchored_h1Target]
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
  -- kernel re-check of the reachable constants of every loaded module that imports one of the named modules
  for m in (#[`PlacementGeometry] : Array Name) do
    if (env.getModuleIdx? m).isNone then
      liftIO <| IO.println s!"KERNEL_RECHECK_OK\tmodule {m} is not loaded: nothing depends on it"
      continue
    let mut dep : Std.HashSet Name := ({} : Std.HashSet Name).insert m
    let mut changed := true
    while changed do
      changed := false
      for i in [0:env.header.moduleNames.size] do
        let mn := env.header.moduleNames[i]!
        if !dep.contains mn && (env.header.moduleData[i]!).imports.any (fun im => dep.contains im.module) then
          dep := dep.insert mn
          changed := true
    let kenv := env.toKernelEnv
    let opts ← getOptions
    let mut checked : Nat := 0
    let mut reachable : Nat := 0
    let mut failed : Nat := 0
    let mut mods : Std.HashSet Name := {}
    for c in seen do
      let some mi := env.getModuleIdxFor? c | continue
      let mn := env.header.moduleNames[mi.toNat]!
      unless dep.contains mn do continue
      let some ci := env.find? c | continue
      reachable := reachable + 1
      mods := mods.insert mn
      let mut decls : Array Declaration := #[.axiomDecl {name := `_recheckT ++ ci.name, levelParams := ci.levelParams, type := ci.type, isUnsafe := false}]
      match ci with
      | .thmInfo t => decls := decls.push (.thmDecl {name := `_recheckV ++ ci.name, levelParams := t.levelParams, type := t.type, value := t.value})
      | .defnInfo d => decls := decls.push (.defnDecl {name := `_recheckV ++ ci.name, levelParams := d.levelParams, type := d.type, value := d.value, hints := .opaque, safety := .safe})
      | .opaqueInfo o => decls := decls.push (.opaqueDecl {name := `_recheckV ++ ci.name, levelParams := o.levelParams, type := o.type, value := o.value, isUnsafe := false})
      | _ => pure ()
      for d in decls do
        checked := checked + 1
        match kenv.addDecl opts d with
        | .ok _ => pure ()
        | .error e =>
          failed := failed + 1
          let msg ← (e.toMessageData opts).toString
          if failed ≤ 20 then liftIO <| IO.println s!"KERNEL_RECHECK_FAIL\t{mn}\t{ci.name}\t{(String.ofList ((msg.toList.take 300).map fun ch => if ch == '\n' then ' ' else ch))}"
    if failed > 0 then throwError "KERNEL RE-CHECK FAILED: {failed} of {checked} checks on the importers of {m}"
    liftIO <| IO.println s!"KERNEL_RECHECK_OK\t{checked} kernel checks, 0 failures: {reachable} reachable constants in {mods.size} of the {dep.size} loaded modules that import {m} (itself included)"
  liftIO <| IO.println "LEAD_GATE_LAST_COMMAND_OK"
