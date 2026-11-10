import IdealStepTwo
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealDesign
  let B := `Poincare4D.BingShrinking
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IdealStepTwoTarget, `IdealStepTwo]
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
  for (p, t) in #[(N ++ `idealCore_holds, N ++ `idealCoreTarget), (N ++ `idealStepTwo_holds, N ++ `idealStepTwoTarget)] do
    let some ci := env.find? p | throwError "Missing proof {p}"
    unless ci.type == mkConst t do throwError "{p} does not have the frozen target type"
    unless ownedNames.contains p do throwError "Owned enumeration misses the proof {p}"
    let some tidx := env.getModuleIdxFor? t | throwError "Missing target {t}"
    unless env.header.moduleNames[tidx.toNat]! == `IdealStepTwoTarget do throwError "Target {t} not in the frozen module"
  let C := `Poincare4D.CompactQuotient
  let S := `Poincare4D.StarLikeSubtype
  for (n, m) in #[
      (N ++ `idealLemma81_holds, `IdealLemma81),
      (N ++ `idealDiskNull_holds, `IdealDiskNull),
      (N ++ `idealStepOne_holds, `IdealStepOne),
      (N ++ `idealDiskDisjoint_holds, `IdealDiskDisjoint),
      (N ++ `IsStepOneMap, `IdealStepOneTarget),
      (N ++ `IsDiskSep, `IdealDiskSepTarget),
      (N ++ `placedDisk, `IdealDiskDisjointTarget),
      (N ++ `closedHole, `IdealDiskHolesTarget),
      (N ++ `stage4, `IdealStagesTarget),
      (N ++ `disk_height_mem_cellN, `DiskShrink),
      (C ++ `compactQuotient_holds, `CompactQuotient),
      (S ++ `starLikeSubtype_holds, `StarLikeSubtype),
      (B ++ `nearHomeomorphismRel_of_countableNull_of_starLike, `NullStarLikeRel),
      (B ++ `NearHomeomorphismRel, `RelativeBing),
      (B ++ `restrictPiece, `Localization),
      (B ++ `IsFlatTwoCell.nonempty_starLikeChart, `FlatCellStar)] do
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
  uses (N ++ `idealStepTwo_holds) (N ++ `stepOne_core)
  uses (N ++ `idealStepTwo_holds) (N ++ `exists_diskQuotient)
  uses (N ++ `idealStepTwo_holds) (N ++ `stepTwo_core)
  uses (N ++ `idealStepTwo_holds) (N ++ `isClosed_collar_image)
  uses (N ++ `idealStepTwo_holds) (N ++ `collar_image_misses_disks)
  uses (N ++ `stepOne_core) (N ++ `idealStepOne_holds)
  uses (N ++ `exists_diskQuotient) (C ++ `compactQuotient_holds)
  uses (N ++ `exists_diskQuotient) (N ++ `idealDiskNull_holds)
  uses (N ++ `stepTwo_core) (B ++ `nearHomeomorphismRel_of_countableNull_of_starLike)
  uses (N ++ `stepTwo_core) (N ++ `idealLemma81_holds)
  uses (N ++ `stepTwo_core) (N ++ `idealDiskNull_holds)
  uses (N ++ `stepTwo_core) (S ++ `starLikeSubtype_holds)
  uses (N ++ `stepTwo_core) (N ++ `diskQuotient_fibre)
  uses (N ++ `idealCore_holds) (N ++ `isCompact_coreK)
  uses (N ++ `idealCore_holds) (N ++ `placedDisk_subset_coreU)
  uses (N ++ `idealCore_holds) (N ++ `coreU_saturated)
  uses (N ++ `idealCore_holds) (N ++ `isOpen_image_coreU)
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "IDEAL_STEP_TWO_EXACT_FROZEN_TYPES_OWNED_STD3_PASS"

#print axioms Poincare4D.IdealDesign.idealCore_holds
#print axioms Poincare4D.IdealDesign.idealStepTwo_holds
