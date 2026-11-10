import RelLevelPair
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.RelLevelStages
  let B := `Poincare4D.BingShrinking
  let W := `Poincare4D.BingShrinking.Whitehead
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`RelLevelStagesTarget, `RelLevelPairTarget, `RelLevelPair]
  let ownedNames : Array Name := Id.run do
    let mut acc : Array Name := #[]
    for i in [0:env.header.moduleNames.size] do
      if owned.contains env.header.moduleNames[i]! then
        acc := acc ++ env.header.moduleData[i]!.constNames
    return acc
  let mut count := 0
  for n in ownedNames do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom then throwError "Owned axiom: {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
    count := count + 1
  let p := N ++ `relLevelPair_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `relLevelPairTarget) do throwError "{p} does not have the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  let some tidx := env.getModuleIdxFor? (N ++ `relLevelPairTarget) | throwError "Missing target"
  unless env.header.moduleNames[tidx.toNat]! == `RelLevelPairTarget do throwError "Target not in the frozen module"
  for (n, m) in #[
      (W ++ `exists_levelMove, `LevelUnclasp),
      (W ++ `fixedLevelMoveData, `LevelUnclasp),
      (W ++ `levelTube, `LevelLoop),
      (W ++ `levelSet, `LevelStages),
      (W ++ `levelProj, `LevelStages),
      (W ++ `solidTorus, `WhiteheadModel),
      (W ++ `isConnected_solidTorus, `WhiteheadModel),
      (B ++ `smallFibres, `BingShrinking),
      (B ++ `isOpen_smallFibres, `BingShrinking),
      (B ++ `injective_of_mem_smallFibres, `BingShrinking),
      (B ++ `surjective_of_mem_closure, `BingShrinking),
      (B ++ `isClosed_agree, `RelativeBing),
      (B ++ `exists_homeomorph_of_pairwise_disjoint_supports, `BoxChartShrinking),
      (`OpenPartialHomeomorph.exists_transport', `StandardStages)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing consumed declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  let body (n : Name) : Option (Array Name) :=
    match env.find? n with
    | some (.thmInfo v) => some v.value.getUsedConstants
    | some (.defnInfo v) => some v.value.getUsedConstants
    | _ => none
  let uses (a b : Name) : CommandElabM Unit := do
    let some b0 := body a | throwError "Missing body {a}"
    let mut acc := b0
    let mut todo := b0.filter (fun c => a.isPrefixOf c && c != a)
    let mut done : Array Name := #[a]
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      if done.contains c then continue
      done := done.push c
      if let some bc := body c then
        acc := acc ++ bc
        todo := todo ++ bc.filter (fun d => a.isPrefixOf d && !done.contains d)
    unless acc.contains b do throwError "{a} does not consume {b}"
  uses (N ++ `relLevelPair_holds) (N ++ `nearHomeomorphismRel_pair)
  uses (N ++ `relLevelPair_holds) (N ++ `torus_dichotomy)
  uses (N ++ `relLevelPair_holds) (W ++ `exists_levelMove)
  uses (N ++ `relLevelPair_holds) (`OpenPartialHomeomorph.exists_transport')
  uses (N ++ `relLevelPair_holds) (B ++ `exists_homeomorph_of_pairwise_disjoint_supports)
  uses (N ++ `nearHomeomorphismRel_pair) (B ++ `injective_of_mem_smallFibres)
  uses (N ++ `nearHomeomorphismRel_pair) (B ++ `surjective_of_mem_closure)
  uses (N ++ `torus_dichotomy) (W ++ `isConnected_solidTorus)
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "REL_LEVEL_PAIR_EXACT_FROZEN_TYPE_OWNED_STD3_PASS"

#print axioms Poincare4D.RelLevelStages.relLevelPair_holds
