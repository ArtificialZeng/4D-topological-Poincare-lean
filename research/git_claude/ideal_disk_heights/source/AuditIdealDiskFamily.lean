import IdealDiskFamily
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealDesign
  let W := `Poincare4D.BingShrinking.Whitehead
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IdealDiskFamilyTarget, `IdealDiskFamily]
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
  let p := N ++ `idealDiskFamily_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `idealDiskFamilyTarget) do throwError "{p} does not have the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  -- consumed declarations come from their true modules
  for (n, m) in #[
      (N ++ `idealDiskHeights_holds, `IdealDiskHeights),
      (N ++ `idealDiskHeightsTarget, `IdealDiskHeightsTarget),
      (N ++ `IsRelDesign, `IdealDiskHeightsTarget),
      (N ++ `OnWord, `IdealDiskHeightsTarget),
      (N ++ `IsPathDesign.isRelDesign_relBelow, `IdealPathDesign),
      (N ++ `IsPathDesign, `IdealPathDesignTarget),
      (N ++ `relBelow, `IdealPathDesignTarget),
      (N ++ `coreTube, `IdealHatchPiecesTarget),
      (W ++ `abs_boxHeight_le, `WhiteheadSpanningDiskBoxHeight),
      (W ++ `CantorExit.gapCentre_sub, `WhiteheadCantorExit),
      (W ++ `CantorExit.gapCentre_add, `WhiteheadCantorExit)] do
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
  uses (N ++ `exists_isDiskHeight) (N ++ `idealDiskHeights_holds)
  uses (N ++ `exists_disk) (N ++ `exists_isDiskHeight)
  uses (N ++ `stepData) (N ++ `exists_disk)
  uses (N ++ `diskData) (N ++ `stepData)
  uses (N ++ `diskData) `WellFounded.fix
  uses (N ++ `diskData_eq) `WellFounded.fix_eq
  uses (N ++ `diskData_spec) (N ++ `diskData_eq)
  uses (N ++ `diskData_spec) (N ++ `stepData_spec)
  uses (N ++ `diskData_spec) (N ++ `IsPathDesign.isRelDesign_relBelow)
  uses (N ++ `exists_tol) (N ++ `exists_pos_le_range)
  uses (N ++ `exists_tol) (N ++ `clr_pos)
  uses (N ++ `tolOf_spec) (N ++ `exists_tol)
  uses (N ++ `tolOf_le_clr) (N ++ `tolOf_spec)
  uses (N ++ `tolOf_le_clr) (N ++ `prevOf_of_lt)
  uses (N ++ `height_near_gap) (W ++ `abs_boxHeight_le)
  uses (N ++ `idealDiskFamily_holds) (N ++ `diskData)
  uses (N ++ `idealDiskFamily_holds) (N ++ `diskData_spec)
  uses (N ++ `idealDiskFamily_holds) (N ++ `tolOf_le_clr)
  uses (N ++ `idealDiskFamily_holds) (N ++ `clr_spec)
  uses (N ++ `idealDiskFamily_holds) (N ++ `height_near_gap)
  -- the predicate is the conclusion of the one-disk target: the restatement is the one-disk theorem itself
  let some ex := env.find? (N ++ `exists_isDiskHeight) | throwError "Missing exists_isDiskHeight"
  match ex with
  | .thmInfo v =>
    unless v.value.getUsedConstants.contains (N ++ `idealDiskHeights_holds) do
      throwError "exists_isDiskHeight is not the one-disk theorem"
  | _ => throwError "exists_isDiskHeight is not a theorem"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "IDEAL_DISK_FAMILY_EXACT_FROZEN_TYPE_OWNED_STD3_SAFETY_PASS"

#print axioms Poincare4D.IdealDesign.idealDiskFamily_holds
