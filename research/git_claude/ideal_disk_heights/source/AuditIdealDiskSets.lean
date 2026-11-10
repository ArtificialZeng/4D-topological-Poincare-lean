import IdealDiskSets
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealDesign
  let W := `Poincare4D.BingShrinking.Whitehead
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IdealDiskSetsTarget, `IdealDiskSets]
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
  let p := N ++ `idealDiskSpatial_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `idealDiskSpatialTarget) do throwError "{p} does not have the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  -- consumed declarations come from their true modules
  for (n, m) in #[
      (N ++ `outer_capsule_subset, `IdealPlacement),
      (N ++ `outer_core_subset, `IdealPlacement),
      (N ++ `subTorus_subset_openT, `IdealPlacement),
      (N ++ `disjoint_subTorus, `IdealPlacement),
      (N ++ `placeMap_coreTube, `IdealPlacement),
      (N ++ `stepMap_eq, `IdealPlacement),
      (N ++ `outerH, `IdealPlacement),
      (N ++ `coreTube_subset_core, `IdealPlacement),
      (N ++ `pathMap_mapsTo_openT, `IdealPlacement),
      (N ++ `placeMap, `IdealPlacementTarget),
      (N ++ `subTorus, `IdealPlacementTarget),
      (N ++ `lastSign, `IdealDiskFamilyTarget),
      (N ++ `pathMap_injOn, `IdealPathTrace),
      (N ++ `pathMap_append, `IdealPathTrace),
      (N ++ `norm_core_le, `IdealStep),
      (N ++ `norm_twist_gauge, `IdealStep),
      (W ++ `truncDisk_inter_preimage, `WhiteheadSpanningDiskCollarTrunc),
      (W ++ `spanMap_truncEdge_not_mem_openTube, `WhiteheadRotatedRelevel),
      (`DS045CantorGapIntervals.wordMap_eq, `CantorGapIntervals),
      (`DS045CantorGapIntervals.wordMap_append, `CantorGapIntervals),
      (`DS045CantorGapIntervals.wordMap_strictMono, `CantorGapIntervals),
      (`Poincare4D.DigitPieceHeights.OnSide, `DigitPieceHeightsTarget)] do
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
  uses (N ++ `onSide_of_near_gap) (N ++ `affine_near)
  uses (N ++ `onSide_of_near_gap) (`DS045CantorGapIntervals.wordMap_eq)
  uses (N ++ `onSide_of_near_gap) (`DS045CantorGapIntervals.wordMap_append)
  uses (N ++ `onSide_of_near_gap) (`DS045CantorGapIntervals.wordMap_strictMono)
  uses (N ++ `capsule_subset) (N ++ `outer_capsule_subset)
  uses (N ++ `stepMap_image_subset_subTorus) (N ++ `norm_core_le)
  uses (N ++ `placeOf_capsule_subset) (N ++ `capsule_subset)
  uses (N ++ `placeOf_capsule_subset) (N ++ `pathMap_cons_image_subset)
  uses (N ++ `disjoint_pathMap_image) (N ++ `pathMap_injOn)
  uses (N ++ `disjoint_capsules) (N ++ `disjoint_subTorus)
  uses (N ++ `disjoint_capsules) (N ++ `placeOf_capsule_subset)
  uses (N ++ `hatch_of_mem_openTube) (W ++ `truncDisk_inter_preimage)
  uses (N ++ `hatch_of_mem_openTube) (W ++ `spanMap_truncEdge_not_mem_openTube)
  uses (N ++ `hatch_of_mem_openTube) (N ++ `pathMap_injOn)
  uses (N ++ `coreTube_of_mem_tube) (N ++ `placeMap_coreTube)
  uses (N ++ `coreTube_of_mem_tube) (N ++ `pathMap_injOn)
  uses (N ++ `later_capsule) (N ++ `capsule_subset)
  uses (N ++ `idealDiskSpatial_holds) (N ++ `onSide_of_near_gap)
  uses (N ++ `idealDiskSpatial_holds) (N ++ `placeOf_capsule_subset)
  uses (N ++ `idealDiskSpatial_holds) (N ++ `disjoint_capsules)
  uses (N ++ `idealDiskSpatial_holds) (N ++ `hatch_of_mem_openTube)
  uses (N ++ `idealDiskSpatial_holds) (N ++ `coreTube_of_mem_tube)
  uses (N ++ `idealDiskSpatial_holds) (N ++ `later_capsule)
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "IDEAL_DISK_SPATIAL_EXACT_FROZEN_TYPE_OWNED_STD3_SAFETY_PASS"

#print axioms Poincare4D.IdealDesign.idealDiskSpatial_holds
