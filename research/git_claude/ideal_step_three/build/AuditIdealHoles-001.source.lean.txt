import IdealHoles
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealDesign
  let B := `Poincare4D.BingShrinking
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IdealHolesTarget, `IdealHoles]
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
  let p := N ++ `idealHoles_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `idealHolesTarget) do throwError "{p} does not have the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  let some tidx := env.getModuleIdxFor? (N ++ `idealHolesTarget) | throwError "Missing target"
  unless env.header.moduleNames[tidx.toNat]! == `IdealHolesTarget do throwError "Target not in the frozen module"
  let C := `Poincare4D.CompactQuotient
  for (n, m) in #[
      (N ++ `closedHole_saturated, `IdealWhDisks),
      (N ++ `hole_disjoint, `IdealDiskHoles),
      (N ++ `idealStepOne_holds, `IdealStepOne),
      (N ++ `IsStepOneMap, `IdealStepOneTarget),
      (N ++ `IsDiskQuotient, `IdealStepTwoTarget),
      (N ++ `coreK, `IdealStepTwoTarget),
      (N ++ `coreU, `IdealStepTwoTarget),
      (N ++ `closedHole, `IdealDiskHolesTarget),
      (N ++ `placedDisk, `IdealDiskDisjointTarget),
      (N ++ `collar_image_misses_disks, `IdealStepTwo),
      (N ++ `closedHole_subset_coreU, `IdealStepTwo),
      (N ++ `isCompact_coreK, `IdealStepTwo),
      (N ++ `stage4_anti, `DiskShrink),
      (C ++ `compactQuotient_holds, `CompactQuotient),
      (B ++ `restrictPiece, `Localization),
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
  uses (N ++ `idealHoles_holds) (N ++ `closedHole_preimage)
  uses (N ++ `idealHoles_holds) (N ++ `closedHole_image_disjoint)
  uses (N ++ `idealHoles_holds) (N ++ `closedHole_image_disjoint_disk)
  uses (N ++ `idealHoles_holds) (N ++ `isClosed_holeImage)
  uses (N ++ `idealHoles_holds) (N ++ `holeImage_disjoint)
  uses (N ++ `idealHoles_holds) (N ++ `holeImage_null)
  uses (N ++ `idealHoles_holds) (N ++ `exists_holeQuotient)
  uses (N ++ `idealHoles_holds) (N ++ `collar_misses_holeImage)
  uses (N ++ `closedHole_preimage) (N ++ `closedHole_saturated)
  uses (N ++ `closedHole_image_disjoint_disk) (N ++ `hole_disjoint)
  uses (N ++ `holeImage_null) (N ++ `idealStepOne_holds)
  uses (N ++ `exists_holeQuotient) (C ++ `compactQuotient_holds)
  uses (N ++ `collar_misses_holeImage) (N ++ `collar_image_misses_disks)
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "IDEAL_HOLES_EXACT_FROZEN_TYPE_OWNED_STD3_PASS"

#print axioms Poincare4D.IdealDesign.idealHoles_holds
