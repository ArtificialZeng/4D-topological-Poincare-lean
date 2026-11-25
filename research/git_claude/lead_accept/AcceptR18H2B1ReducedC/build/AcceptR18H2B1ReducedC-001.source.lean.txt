import H2PChamberPi1R2
import H2PFaceMapsR2
import Lean

/-! The lead's acceptance gate `AcceptR18H2B1ReducedC` for the worker scope `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r18_h2_b1_c`. Compiled in the lead's environment (the
worker's objects first). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. The last
command walks the constant closure of the loaded environment once (see `mkgate.py`). -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`H2PChamberPi1R2, `H2PFaceMapsR2]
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
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K B2S
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace



open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let stx ← match Parser.runParserCategory env `term "∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U} (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ), Nonempty (SlabFaceMapsR2 (jointPushR2 O B X i))" with
    | .ok s => pure s
    | .error e => throwError "EXPECT PARSE Poincare4D.H2N.faceMaps_on_jointR2: {e}"
  let some ci := env.find? `Poincare4D.H2N.faceMaps_on_jointR2 | throwError "missing Poincare4D.H2N.faceMaps_on_jointR2"
  liftTermElabM do
    let expected ← instantiateMVars (← Term.elabType stx)
    unless ci.type == expected do throwError "EXPECT FAILED Poincare4D.H2N.faceMaps_on_jointR2: {ci.type} vs {expected}"
  let p : Name := `Poincare4D.H2N.faceMaps_on_jointR2
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"EXPECT_OK\tPoincare4D.H2N.faceMaps_on_jointR2\t{axs}"


open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let stx ← match Parser.runParserCategory env `term "∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U} (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (hf : ∀ i, Nonempty (SlabFaceMapsR2 (jointPushR2 O B X i))) (hy : ∀ i, Pi1Data ((jointLayoutR2 O B X).Yplus i)) (hq : ∀ i, Pi1Data ((jointLayoutR2 O B X).Qplus i)), ∃ I : ∀ i, SlabFaceMapsR2 (jointPushR2 O B X i), B1TargetR2 (jointLayoutR2 O B X) I" with
    | .ok s => pure s
    | .error e => throwError "EXPECT PARSE Poincare4D.H2N.b1_on_jointR2_of: {e}"
  let some ci := env.find? `Poincare4D.H2N.b1_on_jointR2_of | throwError "missing Poincare4D.H2N.b1_on_jointR2_of"
  liftTermElabM do
    let expected ← instantiateMVars (← Term.elabType stx)
    unless ci.type == expected do throwError "EXPECT FAILED Poincare4D.H2N.b1_on_jointR2_of: {ci.type} vs {expected}"
  let p : Name := `Poincare4D.H2N.b1_on_jointR2_of
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"EXPECT_OK\tPoincare4D.H2N.b1_on_jointR2_of\t{axs}"


open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let stx ← match Parser.runParserCategory env `term "∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U} (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ), Pi1Data ((jointLayoutR2 O B X).Yplus i) ↔ Pi1Data (yChamber O i)" with
    | .ok s => pure s
    | .error e => throwError "EXPECT PARSE Poincare4D.H2N.yplus_pi1Data_iff_chamber: {e}"
  let some ci := env.find? `Poincare4D.H2N.yplus_pi1Data_iff_chamber | throwError "missing Poincare4D.H2N.yplus_pi1Data_iff_chamber"
  liftTermElabM do
    let expected ← instantiateMVars (← Term.elabType stx)
    unless ci.type == expected do throwError "EXPECT FAILED Poincare4D.H2N.yplus_pi1Data_iff_chamber: {ci.type} vs {expected}"
  let p : Name := `Poincare4D.H2N.yplus_pi1Data_iff_chamber
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"EXPECT_OK\tPoincare4D.H2N.yplus_pi1Data_iff_chamber\t{axs}"


open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let stx ← match Parser.runParserCategory env `term "∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U} (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ), Pi1Data ((jointLayoutR2 O B X).Qplus i) ↔ Pi1Data (qChamber O i)" with
    | .ok s => pure s
    | .error e => throwError "EXPECT PARSE Poincare4D.H2N.qplus_pi1Data_iff_chamber: {e}"
  let some ci := env.find? `Poincare4D.H2N.qplus_pi1Data_iff_chamber | throwError "missing Poincare4D.H2N.qplus_pi1Data_iff_chamber"
  liftTermElabM do
    let expected ← instantiateMVars (← Term.elabType stx)
    unless ci.type == expected do throwError "EXPECT FAILED Poincare4D.H2N.qplus_pi1Data_iff_chamber: {ci.type} vs {expected}"
  let p : Name := `Poincare4D.H2N.qplus_pi1Data_iff_chamber
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"EXPECT_OK\tPoincare4D.H2N.qplus_pi1Data_iff_chamber\t{axs}"

end Poincare4D.H2N
end

open Lean Elab Command in
run_cmd do
  -- ONE shared constant-closure walk over the LOADED environment, rooted at every constant of the worker's modules
  -- and every listed proof. `collectAxioms` (Lean 4.35) reads axiom lists stored in the imported objects and skips
  -- unknown constants; this walk reads the constants themselves.
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`H2PChamberPi1R2, `H2PFaceMapsR2]
  let mut todo : Array Name := #[`Poincare4D.H2N.faceMaps_on_jointR2, `Poincare4D.H2N.b1_on_jointR2_of, `Poincare4D.H2N.yplus_pi1Data_iff_chamber, `Poincare4D.H2N.qplus_pi1Data_iff_chamber]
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
  for m in (#[] : Array Name) do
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
