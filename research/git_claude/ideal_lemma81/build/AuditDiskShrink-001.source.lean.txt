import DiskShrink
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealDesign
  let G := `Poincare4D.PieceQuotient
  let S := `Poincare4D.SliceUnclasp
  let B := `Poincare4D.BingShrinking
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`DiskShrinkTarget, `DiskShrink]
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
  let p := N ++ `diskShrink_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `diskShrinkTarget) do throwError "{p} does not have the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  let some tidx := env.getModuleIdxFor? (N ++ `diskShrinkTarget) | throwError "Missing target"
  unless env.header.moduleNames[tidx.toNat]! == `DiskShrinkTarget do throwError "Target not in the frozen module"
  for (n, m) in #[
      (N ++ `mixStage, `MixedStagesTarget),
      (N ++ `stage4, `IdealStagesTarget),
      (N ++ `mixedStages_holds, `MixedStages),
      (N ++ `placedDisk, `IdealDiskDisjointTarget),
      (N ++ `IsDiskFamily, `IdealDiskDisjointTarget),
      (N ++ `IsDiskSep, `IdealDiskSepTarget),
      (N ++ `IsPathDesign, `IdealPathDesignTarget),
      (N ++ `relBelow, `IdealPathDesignTarget),
      (N ++ `lastSign, `IdealDiskFamilyTarget),
      (N ++ `chartOf, `IdealStageShrink),
      (N ++ `piece_subset_chart, `IdealStageShrink),
      (N ++ `first_step_anti, `IdealStageShrink),
      (N ++ `idealDiskSpatial_holds, `IdealDiskSets),
      (N ++ `mem_placedDisk, `IdealDiskDisjoint),
      (N ++ `disjoint_capsule_tube, `IdealDiskHoles),
      (N ++ `pathMap_meridian, `IdealPathTrace),
      (N ++ `twist_gauge_hatchPoint, `IdealHatchPieces),
      (N ++ `cellN_disjoint_of_ne, `IdealWhDisks),
      (N ++ `gap_between, `IdealWhDisks),
      (N ++ `IsPathDesign.ancestor, `IdealPathDesign),
      (S ++ `sliceStages_holds, `SliceUnclasp),
      (S ++ `sliceStagesTarget, `SliceUnclaspTarget),
      (S ++ `angleShift_holds, `AngleShift),
      (S ++ `slice, `SliceUnclaspTarget),
      (B ++ `ShrinksInside, `DefiningSequence),
      (G ++ `IsPieceSystem, `PieceQuotientTarget),
      (G ++ `IsPieceSystem.component, `PieceQuotient)] do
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
  uses (N ++ `diskShrink_holds) (N ++ `shrinksInside_of_sep)
  uses (N ++ `diskShrink_holds) (N ++ `shrinksInside_stage4_of_mixStage)
  uses (N ++ `shrinksInside_stage4_of_mixStage) (N ++ `stage4_subset_mixStage)
  uses (N ++ `shrinksInside_stage4_of_mixStage) (N ++ `mixStage_subset_stage4)
  uses (N ++ `diskShrink_holds) (N ++ `mixedStages_holds)
  uses (N ++ `shrinksInside_of_sep) (S ++ `sliceStages_holds)
  uses (N ++ `shrinksInside_of_sep) (N ++ `exists_goodSlice)
  uses (N ++ `shrinksInside_of_sep) (N ++ `chartOf_disjoint_mixed)
  uses (N ++ `shrinksInside_of_sep) (N ++ `mixStage_component_subset)
  uses (N ++ `shrinksInside_of_sep) (N ++ `chartOf_subset_mixStage)
  uses (N ++ `shrinksInside_of_sep) (N ++ `chart_slice_small)
  uses (N ++ `shrinksInside_of_sep) (N ++ `dChart)
  uses (N ++ `dChart) (N ++ `shiftOf)
  uses (N ++ `dChart) (N ++ `chartOf)
  uses (N ++ `shiftOf) (N ++ `exists_shift)
  uses (N ++ `exists_shift) (S ++ `angleShift_holds)
  uses (N ++ `exists_goodSlice) (N ++ `chart_disk_pair)
  uses (N ++ `exists_goodSlice) (N ++ `chart_word)
  uses (N ++ `chart_disk_pair) (N ++ `chart_disk_point)
  uses (N ++ `chart_disk_pair) (N ++ `angle_of_meridian)
  uses (N ++ `chart_disk_point) (N ++ `idealDiskSpatial_holds)
  uses (N ++ `chart_disk_point) (N ++ `onWord_of_mem_cellN)
  uses (N ++ `chart_disk_point) (N ++ `placeOf_hatch)
  uses (N ++ `chart_disk_point) (N ++ `disjoint_capsule_tube)
  uses (N ++ `chart_slice_small) (N ++ `meridian_small)
  uses (N ++ `meridian_small) (N ++ `pathMap_meridian)
  uses (N ++ `mixStage_component_subset) (N ++ `piece_subset_chart)
  uses (N ++ `mixStage_component_subset) (G ++ `IsPieceSystem.component)
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "DISK_SHRINK_EXACT_FROZEN_TYPE_OWNED_STD3_PASS"

#print axioms Poincare4D.IdealDesign.diskShrink_holds
