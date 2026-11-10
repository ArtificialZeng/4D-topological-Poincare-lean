import IdealDiskHeights
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealDesign
  let D := `Poincare4D.DigitPieceHeights
  let W := `Poincare4D.BingShrinking.Whitehead
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IdealDiskHeightsTarget, `IdealDiskHeights]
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
  let p := N ++ `idealDiskHeights_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `idealDiskHeightsTarget) do throwError "{p} does not have the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  -- consumed declarations come from their true modules
  for (n, m) in #[
      (N ++ `idealHatchPieces_holds, `IdealHatchPieces),
      (N ++ `hatch_trace, `IdealHatchPieces),
      (N ++ `hatchDisk_round, `IdealHatchPieces),
      (N ++ `hatchDisk_nil, `IdealHatchPieces),
      (N ++ `coreTube, `IdealHatchPiecesTarget),
      (N ++ `hatchDisk, `IdealHatchPiecesTarget),
      (N ++ `anglesFrom_add, `IdealPathTrace),
      (N ++ `anglesFrom_finite, `IdealPathTrace),
      (N ++ `pathMap_image_append, `IdealPathTrace),
      (N ++ `pathScale_bounds, `IdealPathTrace),
      (D ++ `digitPieceMargin_holds, `DigitPieceMargin),
      (D ++ `StageInvM, `DigitPieceMarginTarget),
      (D ++ `DigitPieceSystem, `DigitPieceHeightsTarget),
      (D ++ `OnSide, `DigitPieceHeightsTarget),
      (D ++ `side, `DigitPieceHeightsTarget),
      (W ++ `CantorExit.exists_symmetric_cantor_exits, `WhiteheadCantorExit),
      (W ++ `CantorExit.exists_ball_avoiding_gaps, `WhiteheadCantorExitDense),
      (W ++ `boxHeight_of_hatchLow, `WhiteheadSpanningDiskBoxHeight),
      (W ++ `boxHeight_of_hatchHigh, `WhiteheadSpanningDiskBoxHeight),
      (W ++ `boxHeight_clasp_lt, `WhiteheadSpanningDiskBoxHeight),
      (W ++ `injOn_heightLift_iff, `WhiteheadSpanningDiskHeight),
      (W ++ `isFlatTwoCell_heightLift_truncDisk, `WhiteheadSpanningDiskFlat),
      (W ++ `truncDisk_inter_preimage, `WhiteheadSpanningDiskCollarTrunc),
      (W ++ `spanMap_truncEdge_not_mem_openTube, `WhiteheadRotatedRelevel),
      (W ++ `paramPiece_disjoint, `WhiteheadRotatedRelevel),
      (W ++ `dist_hatchHomeo_le, `WhiteheadRotatedRelevel),
      (W ++ `hatchHomeo, `WhiteheadRotatedRelevel),
      (W ++ `spanMap, `WhiteheadSpanningDisk)] do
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
  uses (N ++ `hatchDisk_disjoint_angles) (N ++ `idealHatchPieces_holds)
  uses (N ++ `hatchDisk_disjoint_siblings) (N ++ `idealHatchPieces_holds)
  uses (N ++ `hatchDisk_nest) (N ++ `idealHatchPieces_holds)
  uses (N ++ `hatchDisk_split) (N ++ `anglesFrom_add)
  uses (N ++ `hatchDisk_split) (N ++ `hatchDisk_nest)
  uses (N ++ `pieceK_round) (N ++ `hatchDisk_round)
  uses (N ++ `pieceK_sub_nest) (N ++ `hatchDisk_nest)
  uses (N ++ `pieceK_sub_disjoint) (N ++ `hatchDisk_disjoint_angles)
  uses (N ++ `pieceK_sub_disjoint) (N ++ `hatchDisk_disjoint_siblings)
  uses (N ++ `subSet_finite) (N ++ `anglesFrom_finite)
  uses (N ++ `diskSystem) (N ++ `pieceK)
  uses (N ++ `diskSystem) (N ++ `subSet_finite)
  uses (N ++ `diskSystem) (N ++ `isCompact_pieceK)
  uses (N ++ `diskSystem) (N ++ `pieceK_sub_nest)
  uses (N ++ `diskSystem) (N ++ `pieceK_sub_disjoint)
  uses (N ++ `exact_trace) (N ++ `hatch_trace)
  uses (N ++ `exact_trace) (N ++ `hatchDisk_split)
  uses (N ++ `exact_trace) (N ++ `coreTube_append_subset)
  uses (N ++ `exact_trace) (N ++ `diskSystem)
  uses (N ++ `coreTube_append_subset) (N ++ `pathMap_image_append)
  uses (N ++ `disjoint_hatches) (W ++ `paramPiece_disjoint)
  uses (N ++ `dist_le_of_mem_pieceK) (W ++ `dist_hatchHomeo_le)
  uses (N ++ `idealDiskHeights_holds) (D ++ `digitPieceMargin_holds)
  uses (N ++ `idealDiskHeights_holds) (N ++ `diskSystem)
  uses (N ++ `idealDiskHeights_holds) (N ++ `exact_trace)
  uses (N ++ `idealDiskHeights_holds) (N ++ `disjoint_hatches)
  uses (N ++ `idealDiskHeights_holds) (N ++ `dist_le_of_mem_pieceK)
  uses (N ++ `idealDiskHeights_holds) (N ++ `IsRelDesign.length_le)
  uses (N ++ `idealDiskHeights_holds) (N ++ `pathScale_bounds)
  uses (N ++ `idealDiskHeights_holds) (W ++ `CantorExit.exists_symmetric_cantor_exits)
  uses (N ++ `idealDiskHeights_holds) (W ++ `CantorExit.exists_ball_avoiding_gaps)
  uses (N ++ `idealDiskHeights_holds) (W ++ `boxHeight_clasp_lt)
  uses (N ++ `idealDiskHeights_holds) (W ++ `injOn_heightLift_iff)
  uses (N ++ `idealDiskHeights_holds) (W ++ `isFlatTwoCell_heightLift_truncDisk)
  uses (N ++ `idealDiskHeights_holds) (W ++ `truncDisk_inter_preimage)
  uses (N ++ `idealDiskHeights_holds) (W ++ `spanMap_truncEdge_not_mem_openTube)
  -- the non-vacuity witness is a relative design
  let some nv := env.find? (N ++ `isRelDesign_unary) | throwError "Missing non-vacuity witness"
  unless nv.type.isAppOf (N ++ `IsRelDesign) do throwError "isRelDesign_unary is not an IsRelDesign statement"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "IDEAL_DISK_HEIGHTS_EXACT_FROZEN_TYPE_OWNED_STD3_SAFETY_PASS"

#print axioms Poincare4D.IdealDesign.idealDiskHeights_holds
#print axioms Poincare4D.IdealDesign.isRelDesign_unary
