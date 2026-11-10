import IdealDisks
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealDesign
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IdealDisksTarget, `IdealDisks]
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
  let p := N ++ `idealDisks_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `idealDisksTarget) do throwError "{p} does not have the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  -- consumed declarations come from their true modules
  for (n, m) in #[
      (N ++ `idealDiskFamily_holds, `IdealDiskFamily),
      (N ++ `exists_isDiskFamily, `IdealDiskDisjoint),
      (N ++ `idealDiskDisjoint_holds, `IdealDiskDisjoint),
      (N ++ `idealDiskHoles_holds, `IdealDiskHoles),
      (N ++ `idealDiskLimit_holds, `IdealDiskLimit),
      (N ++ `idealDiskHeights_holds, `IdealDiskHeights),
      (N ++ `idealDiskSpatial_holds, `IdealDiskSets),
      (N ++ `idealPlacement_holds, `IdealPlacement),
      (N ++ `idealPathDesign_holds, `IdealPathDesign),
      (N ++ `isPathDesign_uniform, `IdealPathDesign),
      (N ++ `uniform_nonempty, `IdealPathDesign),
      (N ++ `idealHatchPieces_holds, `IdealHatchPieces),
      (N ++ `idealPathTrace_holds, `IdealPathTrace),
      (N ++ `idealCleanTrace_holds, `IdealCleanTrace),
      (`Poincare4D.DigitPieceHeights.digitPieceMargin_holds, `DigitPieceMargin)] do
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
  uses (N ++ `idealDisks_holds) (N ++ `exists_isDiskFamily)
  uses (N ++ `idealDisks_holds) (N ++ `idealDiskDisjoint_holds)
  uses (N ++ `idealDisks_holds) (N ++ `idealDiskHoles_holds)
  uses (N ++ `idealDisks_holds) (N ++ `idealDiskLimit_holds)
  uses (N ++ `idealDisks_holds) (N ++ `isPathDesign_uniform)
  uses (N ++ `idealDisks_holds) (N ++ `uniform_nil_not_mem)
  uses (N ++ `idealDisks_holds) (N ++ `uniform_nonempty)
  -- the whole chain below the capstone has the three standard axioms only
  for q in #[N ++ `idealDiskFamily_holds, N ++ `idealDiskHeights_holds, N ++ `idealDiskSpatial_holds,
      N ++ `idealPlacement_holds, N ++ `idealPathDesign_holds, N ++ `idealHatchPieces_holds,
      N ++ `idealPathTrace_holds, N ++ `idealCleanTrace_holds,
      `Poincare4D.DigitPieceHeights.digitPieceMargin_holds] do
    let axs ← collectAxioms q
    unless axs.all allowed.contains do throwError "Nonstandard axioms for {q}: {axs}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "IDEAL_DISKS_CAPSTONE_EXACT_FROZEN_TYPE_OWNED_STD3_CHAIN_STD3_PASS"

#print axioms Poincare4D.IdealDesign.idealDisks_holds
