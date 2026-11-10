import IdealStages
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealDesign
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IdealStagesTarget, `IdealStages]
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
  let p := N ++ `idealStages_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `idealStagesTarget) do throwError "{p} does not have the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  -- consumed declarations come from their true modules
  for (n, m) in #[
      (N ++ `IsPathDesign, `IdealPathDesignTarget),
      (N ++ `IsPathDesign.disjoint_tubes, `IdealPathDesign),
      (N ++ `exists_first_diff, `IdealPathDesign),
      (N ++ `pathMap_continuousOn, `IdealPlacement),
      (N ++ `pathMap_append, `IdealPathTrace),
      (N ++ `pathMap_mapsTo, `IdealPathTrace),
      (N ++ `pathMap, `IdealPathTraceTarget),
      (N ++ `closedHole, `IdealDiskHolesTarget),
      (`Poincare4D.BingShrinking.Whitehead.stageT, `WhiteheadSpanningDiskSlice),
      (`Poincare4D.BingShrinking.Whitehead.isCompact_stageT, `WhiteheadUpperDiagonal),
      (`Poincare4D.BingShrinking.Whitehead.isConnected_stageT, `WhiteheadWhComponents),
      (`Poincare4D.BingShrinking.Whitehead.connectedComponentIn_iUnion_subset, `DesignTree),
      (`DS045CantorGapIntervals.wordMap, `CantorGapIntervals),
      (`DS045CantorGapIntervals.gap_width, `CantorGapIntervals),
      (`DS045CantorGapIntervals.finite_length_eq, `CantorGapIntervals)] do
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
  uses (N ++ `idealStages_holds) (N ++ `piece4_disjoint)
  uses (N ++ `idealStages_holds) (N ++ `component_stage4)
  uses (N ++ `idealStages_holds) (N ++ `isCompact_stage4)
  uses (N ++ `piece4_disjoint) (N ++ `IsPathDesign.disjoint_tubes)
  uses (N ++ `piece4_disjoint) (N ++ `cellN_disjoint_split)
  uses (N ++ `cellN_disjoint_split) `DS045CantorGapIntervals.gap_width
  uses (N ++ `component_stage4) `Poincare4D.BingShrinking.Whitehead.connectedComponentIn_iUnion_subset
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "IDEAL_STAGES_EXACT_FROZEN_TYPE_OWNED_STD3_PASS"

#print axioms Poincare4D.IdealDesign.idealStages_holds
