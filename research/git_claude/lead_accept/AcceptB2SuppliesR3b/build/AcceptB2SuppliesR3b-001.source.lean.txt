import B2CBandedSeedHeightR3b
import B2CContinuation7AuditR3b
import B2CExteriorBandR3b
import B2CExteriorBornR3b
import B2CExteriorModelR3b
import B2CExteriorPi1R3b
import B2CExteriorSupplyObstructionR3b
import B2CIntrinsicChartOrbitsR3b
import B2CIntrinsicCoreSeparationR3b
import B2CIntrinsicProjectedRoomR3b
import B2CIsolatedZeroOneDataR3b
import B2CIsolatedZeroOneWindowR3b
import B2CJointPhysicalOrderingR3b
import B2CJointRemainingSuppliesR3b
import B2CLocalPhysicalEndsR3b
import B2COrderedBandedTradeR3b
import B2CPhysicalEndGermR3b
import B2CPhysicalEndRestrictionR3b
import B2CProductReversedExerciseR3b
import B2CProductSeedHeightExerciseR3b
import B2CProductZeroOneCheckR3b
import B2CProductZeroOneExerciseR3b
import B2CReferenceSeedR3b
import B2CRemainingSuppliesR3b
import B2CReversedLowR3b
import B2CReversedOrderingR3b
import B2CSeparatedIsolationSupplyR3b
import B2CSideEndTangencyR3b
import B2CSupportedZeroOneHeightR3b
import B2CTradeCrossingR3b
import B2CZeroOneCompactOrbit
import B2CZeroOneFiniteWindowR3b
import B2CZeroOneHessian
import B2CZeroOneLiteralHeight
import B2CZeroOneLiteralProduct
import B2CZeroOneNativeBirthField
import B2CZeroOneNativeBirthHeight
import B2CZeroOneNativeBirthState
import B2CZeroOneOrbitRoomR3b
import B2CZeroOneProductGoodPairR3b
import B2CZeroOneProductHeight
import B2CZeroOneProductPath
import B2CZeroOneProductPi1
import B2CZeroOneProductState
import B2CZeroOneProductWindowData
import B2CZeroOneWindowCompactness
import Lean

/-! The lead's acceptance gate `AcceptB2SuppliesR3b` for the worker scope `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h2_b2_chain_r16/r3b_reviewed/isolation`. Compiled in the lead's environment (the
worker's objects last). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`B2CBandedSeedHeightR3b, `B2CContinuation7AuditR3b, `B2CExteriorBandR3b, `B2CExteriorBornR3b, `B2CExteriorModelR3b, `B2CExteriorPi1R3b, `B2CExteriorSupplyObstructionR3b, `B2CIntrinsicChartOrbitsR3b, `B2CIntrinsicCoreSeparationR3b, `B2CIntrinsicProjectedRoomR3b, `B2CIsolatedZeroOneDataR3b, `B2CIsolatedZeroOneWindowR3b, `B2CJointPhysicalOrderingR3b, `B2CJointRemainingSuppliesR3b, `B2CLocalPhysicalEndsR3b, `B2COrderedBandedTradeR3b, `B2CPhysicalEndGermR3b, `B2CPhysicalEndRestrictionR3b, `B2CProductReversedExerciseR3b, `B2CProductSeedHeightExerciseR3b, `B2CProductZeroOneCheckR3b, `B2CProductZeroOneExerciseR3b, `B2CReferenceSeedR3b, `B2CRemainingSuppliesR3b, `B2CReversedLowR3b, `B2CReversedOrderingR3b, `B2CSeparatedIsolationSupplyR3b, `B2CSideEndTangencyR3b, `B2CSupportedZeroOneHeightR3b, `B2CTradeCrossingR3b, `B2CZeroOneCompactOrbit, `B2CZeroOneFiniteWindowR3b, `B2CZeroOneHessian, `B2CZeroOneLiteralHeight, `B2CZeroOneLiteralProduct, `B2CZeroOneNativeBirthField, `B2CZeroOneNativeBirthHeight, `B2CZeroOneNativeBirthState, `B2CZeroOneOrbitRoomR3b, `B2CZeroOneProductGoodPairR3b, `B2CZeroOneProductHeight, `B2CZeroOneProductPath, `B2CZeroOneProductPi1, `B2CZeroOneProductState, `B2CZeroOneProductWindowData, `B2CZeroOneWindowCompactness]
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
  liftIO <| IO.println "LEAD_ACCEPT_ACCEPTB2SUPPLIESR3B_PASS"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.B2S.StandaloneR3b.b2R3b_of_local_geometric_supplies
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

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.B2S.StandaloneR3b.b2R3b_of_local_geometric_supplies\t{axs}\tCLOSURE_OK {visited}"
