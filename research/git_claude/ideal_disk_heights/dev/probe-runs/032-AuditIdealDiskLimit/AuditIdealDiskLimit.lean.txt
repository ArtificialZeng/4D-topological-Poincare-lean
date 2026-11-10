import IdealDiskLimit
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealDesign
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IdealDiskLimitTarget, `IdealDiskLimit]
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
  let p := N ++ `idealDiskLimit_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `idealDiskLimitTarget) do throwError "{p} does not have the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  -- consumed declarations come from their true modules
  for (n, m) in #[
      (N ++ `idealDiskSpatial_holds, `IdealDiskSets),
      (N ++ `mem_placedDisk, `IdealDiskDisjoint),
      (N ++ `onSide_height, `IdealDiskDisjoint),
      (N ++ `prefix_or_split, `IdealDiskDisjoint),
      (N ++ `list_exists_concat, `IdealDiskDisjoint),
      (N ++ `disjoint_capsule_tube, `IdealDiskHoles),
      (N ++ `tube_append_subset_open, `IdealDiskHoles),
      (N ++ `IsDiskFamily, `IdealDiskDisjointTarget),
      (N ++ `placedDisk, `IdealDiskDisjointTarget),
      (N ++ `IsDiskHeight, `IdealDiskFamilyTarget),
      (N ++ `IsPathDesign.ancestor, `IdealPathDesign),
      (N ++ `OnWord, `IdealDiskHeightsTarget),
      (`Poincare4D.DigitPieceHeights.onSide_unique, `DigitPieceHeights)] do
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
  uses (N ++ `onWord_comparable) (N ++ `prefix_or_split)
  uses (N ++ `onWord_comparable) (`Poincare4D.DigitPieceHeights.onSide_unique)
  uses (N ++ `limit_point) (N ++ `idealDiskSpatial_holds)
  uses (N ++ `limit_point) (N ++ `onSide_height)
  uses (N ++ `limit_point) (N ++ `disjoint_capsule_tube)
  uses (N ++ `limit_point) (N ++ `chain_nested)
  uses (N ++ `limit_point) (N ++ `IsPathDesign.ancestor)
  uses (N ++ `limit_point) (N ++ `tube_append_subset_open)
  uses (N ++ `mem_limit_gamma) (N ++ `onWord_comparable)
  uses (N ++ `mem_limit_gamma) (N ++ `onWord_rel)
  uses (N ++ `idealDiskLimit_holds) (N ++ `limit_point)
  uses (N ++ `idealDiskLimit_holds) (N ++ `mem_limit_gamma)
  uses (N ++ `idealDiskLimit_holds) (N ++ `onWord_comparable)
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "IDEAL_DISK_LIMIT_EXACT_FROZEN_TYPE_OWNED_STD3_SAFETY_PASS"

#print axioms Poincare4D.IdealDesign.idealDiskLimit_holds
