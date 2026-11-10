import IdealPlacement
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealDesign
  let W := `Poincare4D.BingShrinking.Whitehead
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IdealPlacementTarget, `IdealPlacement]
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
  let p := N ++ `idealPlacement_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `idealPlacementTarget) do throwError "{p} does not have the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  -- consumed declarations come from their true modules
  for (n, m) in #[
      (N ++ `idealStep_apply, `IdealStep),
      (N ++ `norm_core_le, `IdealStep),
      (N ++ `idealStep_norm_lt, `IdealStep),
      (N ++ `stageT_subset_source, `IdealStep),
      (N ++ `norm_cIf, `IdealStep),
      (N ++ `childC_pos, `IdealStep),
      (N ++ `pathMap_mapsTo, `IdealPathTrace),
      (N ++ `pathMap_injOn, `IdealPathTrace),
      (N ++ `pathMap_cons, `IdealPathTrace),
      (N ++ `pathMap_append, `IdealPathTrace),
      (N ++ `rotC, `IdealCleanTraceTarget),
      (N ++ `idealShift, `IdealCleanTraceTarget),
      (N ++ `coreTube, `IdealHatchPiecesTarget),
      (W ++ `IsFlatTwoCell.image_of_openOn, `WhiteheadPlacedFlat),
      (W ++ `splitAmbient, `WhiteheadPlacedFlat),
      (W ++ `spanMap_image_subset, `WhiteheadSpanningDisk),
      (W ++ `norm_spanMap_snd_le, `WhiteheadSpanningDisk),
      (`Poincare4D.ActualTypeIIHatchMeridian.childA_eq, `TypeIIHatchMeridian),
      (`Poincare4D.ActualTypeIIHatchMeridian.childC_eq, `TypeIIHatchMeridian),
      (`Poincare4D.ActualDesignOpenCharts.conjH, `DesignOpenCharts),
      (`Poincare4D.ActualDesignOpenCharts.affH, `DesignOpenCharts)] do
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
  uses (N ++ `stepMap_eq) (N ++ `idealStep_apply)
  uses (N ++ `placeMap_coreTube) (N ++ `stepMap_eq)
  uses (N ++ `placeMap_coreTube) (N ++ `pathMap_append)
  uses (N ++ `coreTube_subset_core) (N ++ `norm_core_le)
  uses (N ++ `outer_capsule_subset) (W ++ `spanMap_image_subset)
  uses (N ++ `subTorus_subset_openT) (`Poincare4D.ActualTypeIIHatchMeridian.childA_eq)
  uses (N ++ `subTorus_subset_openT) (`Poincare4D.ActualTypeIIHatchMeridian.childC_eq)
  uses (N ++ `disjoint_subTorus) (`Poincare4D.ActualTypeIIHatchMeridian.childA_eq)
  uses (N ++ `stepMap_mapsTo_openT) (N ++ `idealStep_norm_lt)
  uses (N ++ `pathMap_continuousOn) (N ++ `stageT_subset_source)
  uses (N ++ `pathMap_isOpen_image) (N ++ `stageT_subset_source)
  uses (N ++ `injOn_lift4_placeMap) (N ++ `pathMap_injOn)
  uses (N ++ `isOpen_image_placeMap) (N ++ `pathMap_isOpen_image)
  uses (N ++ `isOpen_image_lift4_placeMap) (N ++ `isOpen_image_placeMap)
  uses (N ++ `isFlatTwoCell_lift4) (W ++ `IsFlatTwoCell.image_of_openOn)
  uses (N ++ `isFlatTwoCell_lift4) (N ++ `injOn_lift4_placeMap)
  uses (N ++ `isFlatTwoCell_lift4) (N ++ `continuousOn_lift4_placeMap)
  uses (N ++ `isFlatTwoCell_lift4) (N ++ `isOpen_image_lift4_placeMap)
  uses (N ++ `idealPlacement_holds) (N ++ `stepMap_eq)
  uses (N ++ `idealPlacement_holds) (N ++ `placeMap_coreTube)
  uses (N ++ `idealPlacement_holds) (N ++ `subTorus_subset_openT)
  uses (N ++ `idealPlacement_holds) (N ++ `disjoint_subTorus)
  uses (N ++ `idealPlacement_holds) (N ++ `pathMap_isOpen_image)
  uses (N ++ `idealPlacement_holds) (N ++ `isFlatTwoCell_lift4)
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "IDEAL_PLACEMENT_EXACT_FROZEN_TYPE_OWNED_STD3_SAFETY_PASS"

#print axioms Poincare4D.IdealDesign.idealPlacement_holds
