import H3YModelBCompl
import H3YModelBMono
import H3YModelBStage
import H3YModelLift
import H3YModelMiddleR5F
import H3YModelNegChain
import H3YModelNegDomains
import H3YModelNegHalf
import H3YModelNegHelper
import H3YModelNegLift
import H3YModelNegligible
import H3YModelPackageR5F
import Lean

/-! The lead's acceptance gate `AcceptR18H3ModelPackageC` for the worker scope `/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_r18_h3_pkg_c`. Compiled in the lead's environment (the
worker's objects first). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. The last
command walks the constant closure of the loaded environment once (see `mkgate.py`). -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`H3YModelBCompl, `H3YModelBMono, `H3YModelBStage, `H3YModelLift, `H3YModelMiddleR5F, `H3YModelNegChain, `H3YModelNegDomains, `H3YModelNegHalf, `H3YModelNegHelper, `H3YModelNegLift, `H3YModelNegligible, `H3YModelPackageR5F]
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



  liftIO <| IO.println s!"WORKER_MODULES\t{found}\tCONSTANTS\t{count}"

section
open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval
namespace Poincare4D.H3Y
open Poincare4D.H3Y.Model
open Poincare4D.Section10Skeleton (Pi1Negligible)
open Poincare4D.CompactTriadInterface (Sphere2)



open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let stx ← match Parser.runParserCategory env `term "∃ S : Poincare4D.H3Y.H3SceneR5F, Poincare4D.H3Y.ActivePackageR5F S" with
    | .ok s => pure s
    | .error e => throwError "EXPECT PARSE Poincare4D.H3Y.activePackageR5F_inhabited: {e}"
  let some ci := env.find? `Poincare4D.H3Y.activePackageR5F_inhabited | throwError "missing Poincare4D.H3Y.activePackageR5F_inhabited"
  liftTermElabM do
    let expected ← instantiateMVars (← Term.elabType stx)
    unless ci.type == expected do throwError "EXPECT FAILED Poincare4D.H3Y.activePackageR5F_inhabited: {ci.type} vs {expected}"
  let p : Name := `Poincare4D.H3Y.activePackageR5F_inhabited
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"EXPECT_OK\tPoincare4D.H3Y.activePackageR5F_inhabited\t{axs}"


open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let stx ← match Parser.runParserCategory env `term "H3SceneR5F" with
    | .ok s => pure s
    | .error e => throwError "EXPECT PARSE Poincare4D.H3Y.bActiveModelSceneR5F: {e}"
  let some ci := env.find? `Poincare4D.H3Y.bActiveModelSceneR5F | throwError "missing Poincare4D.H3Y.bActiveModelSceneR5F"
  liftTermElabM do
    let expected ← instantiateMVars (← Term.elabType stx)
    unless ci.type == expected do throwError "EXPECT FAILED Poincare4D.H3Y.bActiveModelSceneR5F: {ci.type} vs {expected}"
  let p : Name := `Poincare4D.H3Y.bActiveModelSceneR5F
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"EXPECT_OK\tPoincare4D.H3Y.bActiveModelSceneR5F\t{axs}"


open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let stx ← match Parser.runParserCategory env `term "PackageR5F bActiveModelSceneR5F" with
    | .ok s => pure s
    | .error e => throwError "EXPECT PARSE Poincare4D.H3Y.bActiveModelPackageR5F: {e}"
  let some ci := env.find? `Poincare4D.H3Y.bActiveModelPackageR5F | throwError "missing Poincare4D.H3Y.bActiveModelPackageR5F"
  liftTermElabM do
    let expected ← instantiateMVars (← Term.elabType stx)
    unless ci.type == expected do throwError "EXPECT FAILED Poincare4D.H3Y.bActiveModelPackageR5F: {ci.type} vs {expected}"
  let p : Name := `Poincare4D.H3Y.bActiveModelPackageR5F
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"EXPECT_OK\tPoincare4D.H3Y.bActiveModelPackageR5F\t{axs}"


open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let stx ← match Parser.runParserCategory env `term "ActivePackageR5F bActiveModelSceneR5F" with
    | .ok s => pure s
    | .error e => throwError "EXPECT PARSE Poincare4D.H3Y.bActiveModel_is_active: {e}"
  let some ci := env.find? `Poincare4D.H3Y.bActiveModel_is_active | throwError "missing Poincare4D.H3Y.bActiveModel_is_active"
  liftTermElabM do
    let expected ← instantiateMVars (← Term.elabType stx)
    unless ci.type == expected do throwError "EXPECT FAILED Poincare4D.H3Y.bActiveModel_is_active: {ci.type} vs {expected}"
  let p : Name := `Poincare4D.H3Y.bActiveModel_is_active
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"EXPECT_OK\tPoincare4D.H3Y.bActiveModel_is_active\t{axs}"


open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let stx ← match Parser.runParserCategory env `term "5 ≤ bActiveModelSceneR5F.slabCount ∧ (0 < bActiveModelSceneR5F.Bcount 1) ∧ (∀ i, PathConnectedSpace (bActiveModelSceneR5F.Xmiddle i)) ∧ (bActiveModelPackageR5F.middle.Bpair 1 0).first ≠ (bActiveModelPackageR5F.middle.Bpair 1 0).second ∧ (∀ i x, bActiveModelSceneR5F.charBHeight i x = bActiveModelSceneR5F.Bcut1 i) ∧ (∀ i x, bActiveModelSceneR5F.charXHeight i x = bActiveModelSceneR5F.Xcut1 i) ∧ (∀ i, Bijective (bActiveModelSceneR5F.unverifiedMap i)) ∧ (∀ i j, RelativeGaugeExtension (rootR_pos _) (bActiveModelPackageR5F.towers.minusSourceFraming i j).read.seamGauge (bActiveModelPackageR5F.towers.minusSourceFraming i j).read.outerGauge) ∧ (∀ i j, RelativeGaugeExtension (rootR_pos _) (bActiveModelPackageR5F.towers.minusTargetFraming i j).read.seamGauge (bActiveModelPackageR5F.towers.minusTargetFraming i j).read.outerGauge) ∧ (∀ i j, range (bActiveModelPackageR5F.middle.BminusCollar i j).frame ⊆ bActiveModelPackageR5F.middle.BminusCarrier i j)" with
    | .ok s => pure s
    | .error e => throwError "EXPECT PARSE Poincare4D.H3Y.bActiveModel_obstruction_free: {e}"
  let some ci := env.find? `Poincare4D.H3Y.bActiveModel_obstruction_free | throwError "missing Poincare4D.H3Y.bActiveModel_obstruction_free"
  liftTermElabM do
    let expected ← instantiateMVars (← Term.elabType stx)
    unless ci.type == expected do throwError "EXPECT FAILED Poincare4D.H3Y.bActiveModel_obstruction_free: {ci.type} vs {expected}"
  let p : Name := `Poincare4D.H3Y.bActiveModel_obstruction_free
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"EXPECT_OK\tPoincare4D.H3Y.bActiveModel_obstruction_free\t{axs}"

end Poincare4D.H3Y
end

open Lean Elab Command in
run_cmd do
  -- ONE shared constant-closure walk over the LOADED environment, rooted at every constant of the worker's modules
  -- and every listed proof. `collectAxioms` (Lean 4.35) reads axiom lists stored in the imported objects and skips
  -- unknown constants; this walk reads the constants themselves.
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`H3YModelBCompl, `H3YModelBMono, `H3YModelBStage, `H3YModelLift, `H3YModelMiddleR5F, `H3YModelNegChain, `H3YModelNegDomains, `H3YModelNegHalf, `H3YModelNegHelper, `H3YModelNegLift, `H3YModelNegligible, `H3YModelPackageR5F]
  let mut todo : Array Name := #[`Poincare4D.H3Y.activePackageR5F_inhabited, `Poincare4D.H3Y.bActiveModelSceneR5F, `Poincare4D.H3Y.bActiveModelPackageR5F, `Poincare4D.H3Y.bActiveModel_is_active, `Poincare4D.H3Y.bActiveModel_obstruction_free]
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
