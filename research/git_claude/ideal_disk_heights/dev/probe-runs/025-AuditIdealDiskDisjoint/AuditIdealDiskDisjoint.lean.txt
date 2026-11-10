import IdealDiskDisjoint
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealDesign
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IdealDiskDisjointTarget, `IdealDiskDisjoint]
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
  let p := N ++ `idealDiskDisjoint_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `idealDiskDisjointTarget) do throwError "{p} does not have the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  -- consumed declarations come from their true modules
  for (n, m) in #[
      (N ++ `idealDiskSpatial_holds, `IdealDiskSets),
      (N ++ `placeOf_concat, `IdealDiskSets),
      (N ++ `exists_concat, `IdealDiskSets),
      (N ++ `placeOf, `IdealDiskSetsTarget),
      (N ++ `idealDiskFamily_holds, `IdealDiskFamily),
      (N ++ `IsDiskHeight, `IdealDiskFamilyTarget),
      (N ++ `lastSign, `IdealDiskFamilyTarget),
      (N ++ `IsPathDesign.ancestor, `IdealPathDesign),
      (N ++ `IsPathDesign.eq_of_prefix, `IdealPathDesign),
      (N ++ `IsPathDesign, `IdealPathDesignTarget),
      (N ++ `relBelow, `IdealPathDesignTarget),
      (N ++ `isFlatTwoCell_lift4, `IdealPlacement),
      (N ++ `lift4, `IdealPlacementTarget),
      (N ++ `pathMap_image_append, `IdealPathTrace),
      (N ++ `OnWord, `IdealDiskHeightsTarget),
      (`Poincare4D.DigitPieceHeights.onSide_unique, `DigitPieceHeights),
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
  uses (N ++ `exists_isDiskFamily) (N ++ `idealDiskFamily_holds)
  uses (N ++ `onSide_height) (N ++ `idealDiskSpatial_holds)
  uses (N ++ `disjoint_of_prefix) (N ++ `idealDiskSpatial_holds)
  uses (N ++ `disjoint_of_prefix) (N ++ `IsPathDesign.ancestor)
  uses (N ++ `disjoint_of_prefix) (N ++ `IsPathDesign.eq_of_prefix)
  uses (N ++ `disjoint_of_prefix) (N ++ `common_point)
  uses (N ++ `disjoint_of_prefix) (N ++ `onSide_height)
  uses (N ++ `disjoint_of_prefix) (N ++ `pathMap_image_append)
  uses (N ++ `idealDiskDisjoint_holds) (N ++ `disjoint_of_prefix)
  uses (N ++ `idealDiskDisjoint_holds) (N ++ `prefix_or_split)
  uses (N ++ `idealDiskDisjoint_holds) (N ++ `isFlatTwoCell_lift4)
  uses (N ++ `idealDiskDisjoint_holds) (N ++ `onSide_height)
  uses (N ++ `idealDiskDisjoint_holds) (`Poincare4D.DigitPieceHeights.onSide_unique)
  -- the family predicate is the conclusion of the family target: the restatement is that theorem itself
  let some ex := env.find? (N ++ `exists_isDiskFamily) | throwError "Missing exists_isDiskFamily"
  match ex with
  | .thmInfo v =>
    unless v.value.getUsedConstants.contains (N ++ `idealDiskFamily_holds) do
      throwError "exists_isDiskFamily is not the family theorem"
  | _ => throwError "exists_isDiskFamily is not a theorem"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "IDEAL_DISK_DISJOINT_EXACT_FROZEN_TYPE_OWNED_STD3_SAFETY_PASS"

#print axioms Poincare4D.IdealDesign.idealDiskDisjoint_holds
