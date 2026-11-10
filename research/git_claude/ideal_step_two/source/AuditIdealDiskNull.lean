import IdealDiskNull
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealDesign
  let B := `Poincare4D.BingShrinking
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IdealDiskNullTarget, `IdealDiskNull]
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
  let p := N ++ `idealDiskNull_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `idealDiskNullTarget) do throwError "{p} does not have the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  let some tidx := env.getModuleIdxFor? (N ++ `idealDiskNullTarget) | throwError "Missing target"
  unless env.header.moduleNames[tidx.toNat]! == `IdealDiskNullTarget do throwError "Target not in the frozen module"
  for (n, m) in #[
      (N ++ `one_disk_point, `IdealWhDisks),
      (N ++ `idealDiskDisjoint_holds, `IdealDiskDisjoint),
      (N ++ `idealStepOne_holds, `IdealStepOne),
      (N ++ `IsStepOneMap, `IdealStepOneTarget),
      (N ++ `placedDisk, `IdealDiskDisjointTarget),
      (N ++ `IsDiskFamily, `IdealDiskDisjointTarget),
      (N ++ `later_capsule, `IdealDiskSets),
      (N ++ `disk_height_mem_cellN, `DiskShrink),
      (N ++ `finite_stageIdx, `IdealStages),
      (N ++ `isConnected_piece4, `IdealStages),
      (B ++ `DefiningSequenceData, `DefiningSequence)] do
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
  uses (N ++ `idealDiskNull_holds) (N ++ `one_disk_point)
  uses (N ++ `idealDiskNull_holds) (N ++ `idealDiskDisjoint_holds)
  uses (N ++ `idealDiskNull_holds) (N ++ `idealStepOne_holds)
  uses (N ++ `idealDiskNull_holds) (N ++ `disk_subset_piece)
  uses (N ++ `idealDiskNull_holds) (N ++ `finite_stageIdx)
  uses (N ++ `disk_subset_piece) (N ++ `later_capsule)
  uses (N ++ `disk_subset_piece) (N ++ `disk_height_mem_cellN)
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "IDEAL_DISK_NULL_EXACT_FROZEN_TYPE_OWNED_STD3_PASS"

#print axioms Poincare4D.IdealDesign.idealDiskNull_holds
