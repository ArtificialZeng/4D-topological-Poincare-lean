import IdealStageShrink
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealDesign
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IdealStageShrinkTarget, `IdealStageShrink]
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
  let p := N ++ `idealStageShrink_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `idealStageShrinkTarget) do throwError "{p} does not have the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  -- consumed declarations come from their true modules
  for (n, m) in #[
      (N ++ `stage4, `IdealStagesTarget),
      (N ++ `piece4, `IdealStagesTarget),
      (N ++ `IsPathDesign, `IdealPathDesignTarget),
      (N ++ `piece4_disjoint, `IdealStages),
      (N ++ `component_stage4, `IdealStages),
      (N ++ `idealStages_holds, `IdealStages),
      (N ++ `split_common, `IdealPathDesign),
      (N ++ `pathMap_injOn, `IdealPathTrace),
      (N ++ `stepMap_eq, `IdealPlacement),
      (N ++ `norm_outer_sub, `IdealPlacement),
      (N ++ `outerH, `IdealPlacement),
      (N ++ `stageT_subset_source, `IdealStep),
      (N ++ `norm_twist_gauge, `IdealStep),
      (`Poincare4D.BingShrinking.ShrinksInside, `DefiningSequence),
      (`Poincare4D.BingShrinking.shrinksInside_of_localLevelStages, `LocalLevelUnclasp),
      (`Poincare4D.BingShrinking.Whitehead.localTube, `LocalLevelUnclasp),
      (`Poincare4D.BingShrinking.Whitehead.levelProd, `WhiteheadStages),
      (`Poincare4D.BingShrinking.Whitehead.tubeChart_mem_levelTube, `WhiteheadTube),
      (`Poincare4D.BingShrinking.Whitehead.solidTorus, `WhiteheadModel),
      (`DS045CantorGapIntervals.wordMap_eq, `CantorGapIntervals)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing consumed declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- direct consumption, following generated auxiliary declarations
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
  uses (N ++ `idealStageShrink_holds) `Poincare4D.BingShrinking.shrinksInside_of_localLevelStages
  uses (N ++ `idealStageShrink_holds) (N ++ `chartOf_disjoint)
  uses (N ++ `idealStageShrink_holds) (N ++ `piece_subset_chart)
  uses (N ++ `idealStageShrink_holds) (N ++ `component_stage4)
  uses (N ++ `chartOf_disjoint) (N ++ `first_step_anti)
  uses (N ++ `chartOf_disjoint) (N ++ `piece4_disjoint)
  uses (N ++ `chartOf_disjoint) (N ++ `win_sep)
  uses (N ++ `chartOf_disjoint) (N ++ `outer_unit_ne)
  uses (N ++ `piece_subset_chart) `Poincare4D.BingShrinking.Whitehead.tubeChart_mem_levelTube
  uses (N ++ `piece_subset_chart) (N ++ `winH_surj)
  -- the library criterion and the stages below it have the three standard axioms only
  for q in #[`Poincare4D.BingShrinking.shrinksInside_of_localLevelStages, N ++ `idealStages_holds] do
    let axs ← collectAxioms q
    unless axs.all allowed.contains do throwError "Nonstandard axioms for {q}: {axs}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "IDEAL_STAGE_SHRINK_EXACT_FROZEN_TYPE_OWNED_STD3_PASS"

#print axioms Poincare4D.IdealDesign.idealStageShrink_holds
