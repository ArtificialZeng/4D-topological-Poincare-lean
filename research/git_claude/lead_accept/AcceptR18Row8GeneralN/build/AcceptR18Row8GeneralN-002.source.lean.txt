import A9GComplementConn
import A9GCoreDisjoint
import A9GCrossingsAndBase
import A9GGeneralGeometryR2
import A9ZInhabitantsR2
import Lean

/-! The lead's acceptance gate `AcceptR18Row8GeneralN` for the worker scope `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r18_row8_gen_n`. Compiled in the lead's environment (the
worker's objects first). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. The last
command walks the constant closure of the loaded environment once (see `mkgate.py`). -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`A9GComplementConn, `A9GCoreDisjoint, `A9GCrossingsAndBase, `A9GGeneralGeometryR2]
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


  unless names'.contains `Poincare4D.A9G.generalCollarGeometryR2 do throwError "Poincare4D.A9G.generalCollarGeometryR2 is not in the worker modules"
  liftIO <| IO.println s!"WORKER_MODULES\t{found}\tCONSTANTS\t{count}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.A9G.collarCore_disjoint
  let some _ := env.find? p | throwError "missing root Poincare4D.A9G.collarCore_disjoint"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.A9G.collarCore_disjoint\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.A9G.joinedTorus_disjoint_collarCore
  let some _ := env.find? p | throwError "missing root Poincare4D.A9G.joinedTorus_disjoint_collarCore"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.A9G.joinedTorus_disjoint_collarCore\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.A9G.collarCore_normalCrossings_general
  let some _ := env.find? p | throwError "missing root Poincare4D.A9G.collarCore_normalCrossings_general"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.A9G.collarCore_normalCrossings_general\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.A9G.collarCore_based
  let some _ := env.find? p | throwError "missing root Poincare4D.A9G.collarCore_based"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.A9G.collarCore_based\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.A9G.anyTreeGeometryR2
  let some _ := env.find? p | throwError "missing root Poincare4D.A9G.anyTreeGeometryR2"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.A9G.anyTreeGeometryR2\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.A9G.multiPortA_ne_multiPortB
  let some _ := env.find? p | throwError "missing root Poincare4D.A9G.multiPortA_ne_multiPortB"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.A9G.multiPortA_ne_multiPortB\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.A9G.multiPortA_sign
  let some _ := env.find? p | throwError "missing root Poincare4D.A9G.multiPortA_sign"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.A9G.multiPortA_sign\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.A9G.multiPortB_sign
  let some _ := env.find? p | throwError "missing root Poincare4D.A9G.multiPortB_sign"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.A9G.multiPortB_sign\t{axs}"

section
open Set Topology
namespace Poincare4D.A9G
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open A9X A9Y



open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let stx ← match Parser.runParserCategory env `term "Row3GeometryR32 dualSignMultiPortTree multiPortStageR2 joinSupportR2" with
    | .ok s => pure s
    | .error e => throwError "EXPECT PARSE Poincare4D.A9G.multiPortGeometryR2: {e}"
  let some ci := env.find? `Poincare4D.A9G.multiPortGeometryR2 | throwError "missing Poincare4D.A9G.multiPortGeometryR2"
  liftTermElabM do
    let expected ← instantiateMVars (← Term.elabType stx)
    unless ci.type == expected do throwError "EXPECT FAILED Poincare4D.A9G.multiPortGeometryR2: {ci.type} vs {expected}"
  let p : Name := `Poincare4D.A9G.multiPortGeometryR2
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"EXPECT_OK\tPoincare4D.A9G.multiPortGeometryR2\t{axs}"

end Poincare4D.A9G
end

open Lean Elab Command Meta in
run_cmd do
  -- `Poincare4D.A9G.generalCollarGeometryR2` must have exactly the type of the accepted `Poincare4D.A9Y.unaryCollarGeometryR2` with the binders named hport,k₀,hk removed
  let env := (← getEnv).setExporting false
  let some cp := env.find? `Poincare4D.A9G.generalCollarGeometryR2 | throwError "missing Poincare4D.A9G.generalCollarGeometryR2"
  let some cs := env.find? `Poincare4D.A9Y.unaryCollarGeometryR2 | throwError "missing Poincare4D.A9Y.unaryCollarGeometryR2"
  unless cp.levelParams.length == cs.levelParams.length do throwError "DROP-BINDERS Poincare4D.A9G.generalCollarGeometryR2: universe parameter count differs from Poincare4D.A9Y.unaryCollarGeometryR2"
  let sty := cs.type.instantiateLevelParams cs.levelParams (cp.levelParams.map Level.param)
  let drop : Array Name := #[`hport, `k₀, `hk]
  let derived ← liftTermElabM do
    forallTelescope sty fun xs body => do
      let mut keep : Array Expr := #[]
      let mut seen : Array Name := #[]
      for x in xs do
        let n := (← x.fvarId!.getDecl).userName
        if drop.contains n then seen := seen.push n else keep := keep.push x
      unless seen.size == drop.size && drop.all seen.contains do
        throwError "DROP-BINDERS Poincare4D.A9G.generalCollarGeometryR2: binders found {seen}, expected each of {drop} exactly once"
      let ty ← mkForallFVars keep body
      if ty.hasFVar then throwError "DROP-BINDERS Poincare4D.A9G.generalCollarGeometryR2: a kept binder or the result of Poincare4D.A9Y.unaryCollarGeometryR2 depends on a removed binder"
      return ty
  unless cp.type == derived do throwError "DROP-BINDERS FAILED: Poincare4D.A9G.generalCollarGeometryR2 does not have the type of Poincare4D.A9Y.unaryCollarGeometryR2 with the binders hport,k₀,hk removed"
  liftIO <| IO.println s!"DERIVED_TYPE_OK\tPoincare4D.A9G.generalCollarGeometryR2 : the type of Poincare4D.A9Y.unaryCollarGeometryR2 with its binders hport,k₀,hk removed"

open Lean Elab Command in
run_cmd do
  -- ONE shared constant-closure walk over the LOADED environment, rooted at every constant of the worker's modules
  -- and every listed proof. `collectAxioms` (Lean 4.35) reads axiom lists stored in the imported objects and skips
  -- unknown constants; this walk reads the constants themselves.
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`A9GComplementConn, `A9GCoreDisjoint, `A9GCrossingsAndBase, `A9GGeneralGeometryR2]
  let mut todo : Array Name := #[`Poincare4D.A9G.multiPortGeometryR2, `Poincare4D.A9G.collarCore_disjoint, `Poincare4D.A9G.joinedTorus_disjoint_collarCore, `Poincare4D.A9G.collarCore_normalCrossings_general, `Poincare4D.A9G.collarCore_based, `Poincare4D.A9G.anyTreeGeometryR2, `Poincare4D.A9G.multiPortA_ne_multiPortB, `Poincare4D.A9G.multiPortA_sign, `Poincare4D.A9G.multiPortB_sign, `Poincare4D.A9G.generalCollarGeometryR2]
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
