import IdealHatchPieces
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealDesign
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IdealHatchPiecesTarget, `IdealHatchPieces]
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
  let p := N ++ `idealHatchPieces_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `idealHatchPiecesTarget) do throwError "{p} does not have the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  -- consumed declarations come from their true modules
  for (n, m) in #[
      (N ++ `pathMap_slice, `IdealPathTrace),
      (N ++ `pathMap_meridian, `IdealPathTrace),
      (N ++ `pathMap_disjoint, `IdealPathTrace),
      (N ++ `pathMap_siblings, `IdealPathTrace),
      (N ++ `pathMap_nest, `IdealPathTrace),
      (`Poincare4D.BingShrinking.Whitehead.spanMap_hatchLow_apply, `WhiteheadSpanningDiskTubeHatch),
      (`Poincare4D.BingShrinking.Whitehead.spanMap_hatchHigh_apply, `WhiteheadSpanningDiskTubeHatch),
      (`Poincare4D.BingShrinking.Whitehead.hatchHomeo, `WhiteheadRotatedRelevel),
      (`Poincare4D.BingShrinking.Whitehead.spanMap, `WhiteheadSpanningDisk),
      (`Poincare4D.BingShrinking.Whitehead.tubeChart, `WhiteheadTube)] do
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
  uses (N ++ `spanMap_hatchHomeo) (`Poincare4D.BingShrinking.Whitehead.spanMap_hatchLow_apply)
  uses (N ++ `spanMap_hatchHomeo) (`Poincare4D.BingShrinking.Whitehead.spanMap_hatchHigh_apply)
  uses (N ++ `hatch_trace) (N ++ `pathMap_slice)
  uses (N ++ `hatchDisk_round) (N ++ `pathMap_meridian)
  uses (N ++ `idealHatchPieces_holds) (N ++ `hatch_trace)
  uses (N ++ `idealHatchPieces_holds) (N ++ `hatchDisk_round)
  uses (N ++ `idealHatchPieces_holds) (N ++ `pathMap_disjoint)
  uses (N ++ `idealHatchPieces_holds) (N ++ `pathMap_siblings)
  uses (N ++ `idealHatchPieces_holds) (N ++ `pathMap_nest)
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "IDEAL_HATCH_PIECES_EXACT_FROZEN_TYPE_OWNED_STD3_SAFETY_PASS"

#print axioms Poincare4D.IdealDesign.idealHatchPieces_holds
