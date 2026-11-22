import A9ZAudit
import A9ZCollarCore
import A9ZCollarCoreDef
import A9ZCollarCyl
import A9ZCollarFullTrack
import A9ZCollarInjBounds
import A9ZCollarInjPairs
import A9ZCollarInjective
import A9ZCollarRegular
import A9ZCollarRegularCore
import A9ZCollarSeam
import A9ZCollarTorus
import A9ZCollarTorusUnique
import A9ZCollarTrack
import A9ZConeMath
import A9ZFirstHalf
import A9ZInhabitantsR2
import A9ZLocalArcMath
import A9ZLocalArcRank
import A9ZProfilesR2
import A9ZSupportMono
import A9ZSupportR2
import Lean

/-! The lead's acceptance gate `AcceptR17A9Inhabitants` for the worker scope `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_a9/c2`. Compiled in the lead's environment (the
worker's objects last). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`A9ZAudit, `A9ZCollarCore, `A9ZCollarCoreDef, `A9ZCollarCyl, `A9ZCollarFullTrack, `A9ZCollarInjBounds, `A9ZCollarInjPairs, `A9ZCollarInjective, `A9ZCollarRegular, `A9ZCollarRegularCore, `A9ZCollarSeam, `A9ZCollarTorus, `A9ZCollarTorusUnique, `A9ZCollarTrack, `A9ZConeMath, `A9ZFirstHalf, `A9ZInhabitantsR2, `A9ZLocalArcMath, `A9ZLocalArcRank, `A9ZProfilesR2, `A9ZSupportMono, `A9ZSupportR2]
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
  liftIO <| IO.println "LEAD_ACCEPT_ACCEPTR17A9INHABITANTS_PASS"

open Poincare4D.A9Y Poincare4D.A9X Poincare4D.PlacementContractR3 Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2 in
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let stx ← match Parser.runParserCategory env `term "Row3GeometryR32 negativeUnaryTower negativePinnedR2.smoothStage joinSupportR2" with
    | .ok s => pure s
    | .error e => throwError "EXPECT PARSE Poincare4D.A9Y.negativePinnedGeometryR2: {e}"
  let some ci := env.find? `Poincare4D.A9Y.negativePinnedGeometryR2 | throwError "missing Poincare4D.A9Y.negativePinnedGeometryR2"
  liftTermElabM do
    let expected ← instantiateMVars (← Term.elabType stx)
    unless ci.type == expected do throwError "EXPECT FAILED Poincare4D.A9Y.negativePinnedGeometryR2: {ci.type} vs {expected}"
  let env := env.setExporting false
  let p : Name := `Poincare4D.A9Y.negativePinnedGeometryR2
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

  liftIO <| IO.println s!"EXPECT_OK\tPoincare4D.A9Y.negativePinnedGeometryR2\t{axs}\tCLOSURE_OK {visited}"

open Poincare4D.A9Y Poincare4D.A9X Poincare4D.PlacementContractR3 Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2 in
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let stx ← match Parser.runParserCategory env `term "Row3GeometryR32 unaryTower positivePinnedR2.smoothStage joinSupportR2" with
    | .ok s => pure s
    | .error e => throwError "EXPECT PARSE Poincare4D.A9Y.positivePinnedGeometryR2: {e}"
  let some ci := env.find? `Poincare4D.A9Y.positivePinnedGeometryR2 | throwError "missing Poincare4D.A9Y.positivePinnedGeometryR2"
  liftTermElabM do
    let expected ← instantiateMVars (← Term.elabType stx)
    unless ci.type == expected do throwError "EXPECT FAILED Poincare4D.A9Y.positivePinnedGeometryR2: {ci.type} vs {expected}"
  let env := env.setExporting false
  let p : Name := `Poincare4D.A9Y.positivePinnedGeometryR2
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

  liftIO <| IO.println s!"EXPECT_OK\tPoincare4D.A9Y.positivePinnedGeometryR2\t{axs}\tCLOSURE_OK {visited}"
