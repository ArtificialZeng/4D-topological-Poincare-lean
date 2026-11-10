import IdealHoleCone
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealDesign
  let B := `Poincare4D.BingShrinking
  let W := `Poincare4D.BingShrinking.Whitehead
  let C := `Poincare4D.CompactQuotient
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IdealHoleConeTarget, `IdealHoleCone]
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
  let p := N ++ `idealHoleCone_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `idealHoleConeTarget) do throwError "{p} does not have the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  let some tidx := env.getModuleIdxFor? (N ++ `idealHoleConeTarget) | throwError "Missing target"
  unless env.header.moduleNames[tidx.toNat]! == `IdealHoleConeTarget do throwError "Target not in the frozen module"
  for d in #[`lonW, `holeHom, `holeRay, `faceModel, `HoleCRel, `HoleModRel, `IsHoleCQuotient, `IsHoleModQuotient] do
    let some idx := env.getModuleIdxFor? (N ++ d) | throwError "Missing frozen definition {d}"
    unless env.header.moduleNames[idx.toNat]! == `IdealHoleConeTarget do
      throwError "Frozen definition not in the frozen module: {d}"
  for (n, m) in #[
      (N ++ `exists_chain, `IdealWhDisks),
      (N ++ `chain_word, `IdealWhDisks),
      (N ++ `closedHole_saturated, `IdealWhDisks),
      (N ++ `no_disk_at_gap, `IdealWhDisks),
      (N ++ `own_hole, `IdealDiskHoles),
      (N ++ `placedDisk_subset_coreU, `IdealStepTwo),
      (N ++ `closedHole_subset_coreU, `IdealStepTwo),
      (N ++ `isCompact_coreK, `IdealStepTwo),
      (N ++ `isCompact_closedHole, `IdealHoles),
      (N ++ `isCompact_tube, `IdealStages),
      (N ++ `subTorus_subset_openT, `IdealPlacement),
      (N ++ `pathMap_cons_image_subset, `IdealDiskSets),
      (N ++ `pathMap_injOn, `IdealPathTrace),
      (N ++ `pathMap_mapsTo, `IdealPathTrace),
      (N ++ `pathMap_append, `IdealPathTrace),
      (N ++ `isPieceSystem_stage, `IdealStepOne),
      (N ++ `samePiece_iff, `IdealStepOne),
      (N ++ `idealDiskDisjoint_holds, `IdealDiskDisjoint),
      (N ++ `IsPathDesign, `IdealPathDesignTarget),
      (N ++ `IsDiskFamily, `IdealDiskDisjointTarget),
      (N ++ `IsDiskHeight, `IdealDiskFamilyTarget),
      (N ++ `IsStepOneMap, `IdealStepOneTarget),
      (N ++ `IsDiskQuotient, `IdealStepTwoTarget),
      (N ++ `SameStagePiece, `IdealStepOneTarget),
      (N ++ `piece4, `IdealStagesTarget),
      (N ++ `closedHole, `IdealDiskHolesTarget),
      (N ++ `placedDisk, `IdealDiskDisjointTarget),
      (N ++ `placedEdge, `IdealDiskHolesTarget),
      (N ++ `coreK, `IdealStepTwoTarget),
      (N ++ `coreU, `IdealStepTwoTarget),
      (N ++ `lift4, `IdealPlacementTarget),
      (N ++ `pathMap, `IdealPathTraceTarget),
      (N ++ `lastSign, `IdealDiskFamilyTarget),
      (C ++ `compactQuotient_holds, `CompactQuotient),
      (B ++ `restrictPiece, `Localization),
      (W ++ `spanMap_innerCircleMap, `WhiteheadSpanningDiskCollarRetained),
      (W ++ `collarNormal, `WhiteheadSpanningDiskTubeCollar),
      (W ++ `tubeChart, `WhiteheadTube),
      (`Poincare4D.ActualDesignOpenCharts.gaugeH, `DesignOpenCharts),
      (`Poincare4D.ActualDesignOpenCharts.twistH, `DesignOpenCharts),
      (W ++ `CantorExit.gapCentre, `WhiteheadCantorExit),
      (W ++ `CantorExit.gapHalfWidth, `WhiteheadCantorExit),
      (`DS045CantorGapIntervals.closedGap, `CantorGapIntervals)] do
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
  let main := N ++ `idealHoleCone_holds
  for l in #[`norm_lonW, `continuous_lonW, `placedEdge_eq, `holeRay_mem_closedHole, `holeRay_one,
      `exists_face_margin, `disk_in_tube, `holeCRel_equivalence, `isClosed_holeCRel, `holeModRel_equivalence,
      `isClosed_holeModRel, `holeCRel_subset_mod, `holeRay_mem_coreU, `holeModRel_saturated, `holeRay_inj,
      `exists_core_quotient] do
    uses main (N ++ l)
  -- the review dispositions (REVIEW-H3-20261110.md): the named lemmas exist in the proof module
  for l in #[`exists_tube_margin, `face_margin_of_tube, `exists_face_margin, `norm_holeHom_le',
      `holeRay_notMem_disk, `holeRay_mem_coreU, `holeRay_height_mem_iff] do
    unless ownedNames.contains (N ++ l) do throwError "Missing named lemma of the review disposition: {l}"
  uses (N ++ `exists_face_margin) (N ++ `exists_tube_margin)
  uses (N ++ `exists_face_margin) (N ++ `face_margin_of_tube)
  uses (N ++ `face_margin_of_tube) (N ++ `exists_chain)
  uses (N ++ `face_margin_of_tube) (N ++ `pathMap_injOn)
  uses (N ++ `placedEdge_eq) (W ++ `spanMap_innerCircleMap)
  uses (N ++ `holeCRel_equivalence) (N ++ `closedHole_saturated)
  uses (N ++ `holeModRel_equivalence) (N ++ `holeRay_inj)
  uses (N ++ `holeModRel_equivalence) (N ++ `holeRay_notMem_disk)
  uses (N ++ `exists_core_quotient) (C ++ `compactQuotient_holds)
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "IDEAL_HOLE_CONE_EXACT_FROZEN_TYPE_OWNED_STD3_PASS"

#print axioms Poincare4D.IdealDesign.idealHoleCone_holds
