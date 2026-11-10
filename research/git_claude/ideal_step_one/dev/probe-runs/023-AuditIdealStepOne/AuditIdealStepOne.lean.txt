import IdealStepOne
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealDesign
  let G := `Poincare4D.PieceQuotient
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IdealStepOneTarget, `IdealStepOne]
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
  let p := N ++ `idealStepOne_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `idealStepOneTarget) do throwError "{p} does not have the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  -- consumed declarations come from their true modules
  for (n, m) in #[
      (N ++ `stage4, `IdealStagesTarget),
      (N ++ `piece4, `IdealStagesTarget),
      (N ++ `IsPathDesign, `IdealPathDesignTarget),
      (N ++ `stageIdx, `IdealStages),
      (N ++ `piece4_disjoint, `IdealStages),
      (N ++ `piece4_concat_subset, `IdealStages),
      (N ++ `idealStageShrink_holds, `IdealStageShrink),
      (N ++ `idealStageShrinkTarget, `IdealStageShrinkTarget),
      (N ++ `win_arith, `IdealStageShrink),
      (N ++ `pathMap_isOpen_image, `IdealPlacement),
      (G ++ `pieceQuotient_holds, `PieceQuotient),
      (G ++ `pieceQuotientTarget, `PieceQuotientTarget),
      (G ++ `IsPieceSystem, `PieceQuotientTarget),
      (G ++ `IsPieceQuotient, `PieceQuotientTarget),
      (`Poincare4D.BingShrinking.DefiningSequenceData, `DefiningSequence)] do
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
  uses (N ++ `idealStepOne_holds) (G ++ `pieceQuotient_holds)
  uses (N ++ `idealStepOne_holds) (N ++ `isPieceSystem_stage)
  uses (N ++ `idealStepOne_holds) (N ++ `idealStageShrink_holds)
  uses (N ++ `idealStepOne_holds) (N ++ `isStepOneMap_iff)
  -- the theorems below have the three standard axioms only
  for q in #[G ++ `pieceQuotient_holds, N ++ `idealStageShrink_holds, N ++ `idealStages_holds] do
    let axs ← collectAxioms q
    unless axs.all allowed.contains do throwError "Nonstandard axioms for {q}: {axs}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "IDEAL_STEP_ONE_EXACT_FROZEN_TYPE_OWNED_STD3_PASS"

#print axioms Poincare4D.IdealDesign.idealStepOne_holds
