import IdealDiskHoles
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealDesign
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IdealDiskHolesTarget, `IdealDiskHoles]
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
  let p := N ++ `idealDiskHoles_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `idealDiskHolesTarget) do throwError "{p} does not have the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  -- consumed declarations come from their true modules
  for (n, m) in #[
      (N ++ `idealDiskSpatial_holds, `IdealDiskSets),
      (N ++ `placeOf_concat, `IdealDiskSets),
      (N ++ `placeOf_capsule_subset, `IdealDiskSets),
      (N ++ `disjoint_pathMap_image, `IdealDiskSets),
      (N ++ `pathMap_cons_image_subset, `IdealDiskSets),
      (N ++ `mem_placedDisk, `IdealDiskDisjoint),
      (N ++ `onSide_height, `IdealDiskDisjoint),
      (N ++ `prefix_or_split, `IdealDiskDisjoint),
      (N ++ `IsDiskFamily, `IdealDiskDisjointTarget),
      (N ++ `placedDisk, `IdealDiskDisjointTarget),
      (N ++ `IsDiskHeight, `IdealDiskFamilyTarget),
      (N ++ `IsPathDesign.ancestor, `IdealPathDesign),
      (N ++ `IsPathDesign.eq_of_prefix, `IdealPathDesign),
      (N ++ `stepMap_eq, `IdealPlacement),
      (N ++ `disjoint_subTorus, `IdealPlacement),
      (N ++ `pathMap_norm_lt, `IdealPathTrace),
      (N ++ `norm_twist_gauge, `IdealStep),
      (`Poincare4D.BingShrinking.Whitehead.truncDisk_inter_preimage, `WhiteheadSpanningDiskCollarTrunc),
      (`Poincare4D.BingShrinking.Whitehead.CantorExit.gapCentre_mem_closedGap, `WhiteheadCantorExit),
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
  uses (N ++ `disjoint_capsule_tube) (N ++ `disjoint_subTorus)
  uses (N ++ `disjoint_capsule_tube) (N ++ `placeOf_capsule_subset)
  uses (N ++ `placeOf_closedTube) (N ++ `stepMap_eq)
  uses (N ++ `hole_disjoint_of_prefix) (N ++ `idealDiskSpatial_holds)
  uses (N ++ `hole_disjoint_of_prefix) (N ++ `IsPathDesign.ancestor)
  uses (N ++ `hole_disjoint_of_prefix) (N ++ `disjoint_capsule_tube)
  uses (N ++ `hole_disjoint_of_prefix) (N ++ `tube_append_subset_open)
  uses (N ++ `hole_disjoint) (N ++ `hole_disjoint_of_prefix)
  uses (N ++ `hole_disjoint) (N ++ `onSide_height)
  uses (N ++ `hole_disjoint) (N ++ `prefix_or_split)
  uses (N ++ `hole_disjoint) (N ++ `not_mem_closedGap_of_onSide)
  uses (N ++ `own_hole) (N ++ `idealDiskSpatial_holds)
  uses (N ++ `own_hole) (`Poincare4D.BingShrinking.Whitehead.truncDisk_inter_preimage)
  uses (N ++ `own_hole) (N ++ `placeOf_closedTube)
  uses (N ++ `own_hole) (N ++ `coreTube_nil_subset)
  uses (N ++ `stage_containment) (N ++ `IsPathDesign.ancestor)
  uses (N ++ `stage_containment) (N ++ `idealDiskSpatial_holds)
  uses (N ++ `idealDiskHoles_holds) (N ++ `hole_disjoint)
  uses (N ++ `idealDiskHoles_holds) (N ++ `own_hole)
  uses (N ++ `idealDiskHoles_holds) (N ++ `stage_containment)
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "IDEAL_DISK_HOLES_EXACT_FROZEN_TYPE_OWNED_STD3_SAFETY_PASS"

#print axioms Poincare4D.IdealDesign.idealDiskHoles_holds
