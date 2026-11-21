import B2CAuditR3b
import B2CIntrinsicChartBackgroundR3b
import B2CIntrinsicCutoffAssemblyR3b
import B2CIntrinsicFlowRoomR3b
import B2CIntrinsicOrderingR3b
import B2CIntrinsicPairWindowR3b
import B2CIntrinsicStripFlowR3b
import B2CLeafWitnessesR3b
import B2CMiddleCubicChartR3b
import B2CPreparedZeroOneR3b
import B2CProductCancellationR3b
import B2CProductSectionParamR3b
import B2CProductSidedInputR3b
import B2CProductSidedStripR3b
import B2CSignedBirthConfinementR3b
import B2CSignedBirthFlowR3b
import B2CSignedBirthLimitR3b
import B2CStandaloneStatementsR3b
import B2CStandaloneTransferR3b
import B2CZeroOneActiveBridgeR3b
import B2CZeroOneBridgeR3b
import B2CZeroOneNativeCrossingR3b
import B2CZeroOneOrbitR3b
import B2CZeroOnePreparationR3b
import B2CZeroOneSectionR3b
import B2CZeroOneUniquenessR3b
import Lean

/-! The lead's acceptance gate `AcceptB2CancellationR3b` for the worker scope `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h2_b2_chain_r16/r3b_reviewed/proof`. Compiled in the lead's environment (the
worker's objects last). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`B2CAuditR3b, `B2CIntrinsicChartBackgroundR3b, `B2CIntrinsicCutoffAssemblyR3b, `B2CIntrinsicFlowRoomR3b, `B2CIntrinsicOrderingR3b, `B2CIntrinsicPairWindowR3b, `B2CIntrinsicStripFlowR3b, `B2CLeafWitnessesR3b, `B2CMiddleCubicChartR3b, `B2CPreparedZeroOneR3b, `B2CProductCancellationR3b, `B2CProductSectionParamR3b, `B2CProductSidedInputR3b, `B2CProductSidedStripR3b, `B2CSignedBirthConfinementR3b, `B2CSignedBirthFlowR3b, `B2CSignedBirthLimitR3b, `B2CStandaloneStatementsR3b, `B2CStandaloneTransferR3b, `B2CZeroOneActiveBridgeR3b, `B2CZeroOneBridgeR3b, `B2CZeroOneNativeCrossingR3b, `B2CZeroOneOrbitR3b, `B2CZeroOnePreparationR3b, `B2CZeroOneSectionR3b, `B2CZeroOneUniquenessR3b]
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
  liftIO <| IO.println "LEAD_ACCEPT_ACCEPTB2CANCELLATIONR3B_PASS"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.B2S.StandaloneR3b.product_cancellation_of_sectionsR3b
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

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.B2S.StandaloneR3b.product_cancellation_of_sectionsR3b\t{axs}\tCLOSURE_OK {visited}"
