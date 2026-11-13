import PCA2AngleBounds
import PCA2Audit
import PCA2Audit4
import PCA2Audit5
import PCA2Audit6
import PCA2Boundary
import PCA2Certified
import PCA2ConeControl
import PCA2ConeMem
import PCA2Coords2
import PCA2Coords2Audit
import PCA2Emb
import PCA2EmbMain
import PCA2EmbWindow
import PCA2Embedding
import PCA2EmbeddingAudit
import PCA2Formula
import PCA2Inj
import PCA2InjAngles
import PCA2InjMain
import PCA2InjRegions
import PCA2Junction
import PCA2JunctionSmall
import PCA2JunctionUniform
import PCA2Main
import PCA2MainAudit
import PCA2MainS
import PCA2OffOuter
import PCA2OffTubes
import PCA2Profile
import PCA2ReadoutAgree
import PCA2ReadoutAngles
import PCA2ReadoutDef
import PCA2ReadoutInj
import PCA2ReadoutLeft
import PCA2ReadoutPieces
import PCA2Separation
import PCA2SeparationAudit
import PCA2SmallChoice
import PCA2SmallData
import PCA2Smooth
import PCA2SmoothAudit
import PCA2SmoothNeg
import PCA2Transition
import PCA2TransitionAudit
import PCA2UniformAudit
import PCA2UniformData
import PCA2UniformDataAudit
import PCA2Width
import PCA2WindowLift
import Lean

/-! The lead's acceptance gate `AcceptPCollA2ReadoutWIP` for the worker scope `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_parent_collar_a2`. Compiled in the lead's environment (the
worker's objects last). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`PCA2AngleBounds, `PCA2Audit, `PCA2Audit4, `PCA2Audit5, `PCA2Audit6, `PCA2Boundary, `PCA2Certified, `PCA2ConeControl, `PCA2ConeMem, `PCA2Coords2, `PCA2Coords2Audit, `PCA2Emb, `PCA2EmbMain, `PCA2EmbWindow, `PCA2Embedding, `PCA2EmbeddingAudit, `PCA2Formula, `PCA2Inj, `PCA2InjAngles, `PCA2InjMain, `PCA2InjRegions, `PCA2Junction, `PCA2JunctionSmall, `PCA2JunctionUniform, `PCA2Main, `PCA2MainAudit, `PCA2MainS, `PCA2OffOuter, `PCA2OffTubes, `PCA2Profile, `PCA2ReadoutAgree, `PCA2ReadoutAngles, `PCA2ReadoutDef, `PCA2ReadoutInj, `PCA2ReadoutLeft, `PCA2ReadoutPieces, `PCA2Separation, `PCA2SeparationAudit, `PCA2SmallChoice, `PCA2SmallData, `PCA2Smooth, `PCA2SmoothAudit, `PCA2SmoothNeg, `PCA2Transition, `PCA2TransitionAudit, `PCA2UniformAudit, `PCA2UniformData, `PCA2UniformDataAudit, `PCA2Width, `PCA2WindowLift]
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
  liftIO <| IO.println "LEAD_ACCEPT_ACCEPTPCOLLA2READOUTWIP_PASS"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.ParentCollarLead.PCA2.actual_local_inj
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

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.ParentCollarLead.PCA2.actual_local_inj\t{axs}\tCLOSURE_OK {visited}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.ParentCollarLead.PCA2.window_openEmbedding_of_readout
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

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.ParentCollarLead.PCA2.window_openEmbedding_of_readout\t{axs}\tCLOSURE_OK {visited}"
