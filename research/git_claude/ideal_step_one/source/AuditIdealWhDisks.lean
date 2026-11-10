import IdealWhDisks
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealDesign
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IdealWhDisksTarget, `IdealWhDisks]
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
  let p := N ++ `idealWhDisks_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `idealWhDisksTarget) do throwError "{p} does not have the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  -- consumed declarations come from their true modules
  for (n, m) in #[
      (N ++ `SameStagePiece, `IdealStepOneTarget),
      (N ++ `piece4, `IdealStagesTarget),
      (N ++ `IsPathDesign, `IdealPathDesignTarget),
      (N ++ `IsDiskFamily, `IdealDiskDisjointTarget),
      (N ++ `placedDisk, `IdealDiskDisjointTarget),
      (N ++ `closedHole, `IdealDiskHolesTarget),
      (N ++ `limitSet, `IdealDiskLimitTarget),
      (N ++ `idealDiskLimit_holds, `IdealDiskLimit),
      (N ++ `idealDiskHoles_holds, `IdealDiskHoles),
      (N ++ `onWord_comparable, `IdealDiskLimit),
      (N ++ `piece4_disjoint, `IdealStages),
      (N ++ `cellN_disjoint_split, `IdealStages),
      (N ++ `loN_concat, `IdealStageShrink),
      (N ++ `hiN_concat, `IdealStageShrink),
      (N ++ `wordMap_affine, `IdealStageShrink)] do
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
  uses (N ++ `idealWhDisks_holds) (N ++ `same_height)
  uses (N ++ `idealWhDisks_holds) (N ++ `closedHole_saturated)
  uses (N ++ `idealWhDisks_holds) (N ++ `no_disk_at_gap)
  uses (N ++ `idealWhDisks_holds) (N ++ `one_disk_point)
  uses (N ++ `one_disk_point) (N ++ `idealDiskLimit_holds)
  uses (N ++ `one_disk_point) (N ++ `no_disk_at_gap)
  uses (N ++ `no_disk_at_gap) (N ++ `idealDiskHoles_holds)
  uses (N ++ `exists_chain) (N ++ `chain_step)
  -- the theorems below have the three standard axioms only
  for q in #[N ++ `idealDiskLimit_holds, N ++ `idealDiskHoles_holds, N ++ `idealStages_holds] do
    let axs ← collectAxioms q
    unless axs.all allowed.contains do throwError "Nonstandard axioms for {q}: {axs}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "IDEAL_WH_DISKS_EXACT_FROZEN_TYPE_OWNED_STD3_PASS"

#print axioms Poincare4D.IdealDesign.idealWhDisks_holds
