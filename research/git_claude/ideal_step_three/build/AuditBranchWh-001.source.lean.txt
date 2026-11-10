import BranchWh
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealDesign
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`BranchWhTarget, `BranchWh]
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
  let p := N ++ `branchWh_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `branchWhTarget) do throwError "{p} does not have the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  let some tidx := env.getModuleIdxFor? (N ++ `branchWhTarget) | throwError "Missing target"
  unless env.header.moduleNames[tidx.toNat]! == `BranchWhTarget do throwError "Target not in the frozen module"
  for (n, m) in #[
      (N ++ `IsPathDesign, `IdealPathDesignTarget),
      (N ++ `idealPathDesign_holds, `IdealPathDesign),
      (N ++ `SameStagePiece, `IdealStepOneTarget),
      (N ++ `cellN, `IdealStagesTarget),
      (N ++ `pathMap, `IdealPathTraceTarget),
      (`Poincare4D.PieceQuotient.IsPieceSystem, `PieceQuotientTarget),
      (`Poincare4D.PieceQuotient.SamePiece, `PieceQuotientTarget),
      (`Poincare4D.PieceQuotient.pieceStage, `PieceQuotientTarget)] do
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
  uses (N ++ `branchWh_holds) (N ++ `isPieceSystem_branch)
  uses (N ++ `branchWh_holds) (N ++ `sameStage_iff_branch)
  uses (N ++ `branchWh_holds) (N ++ `isPieceSystem_below)
  uses (N ++ `branchWh_holds) (N ++ `samePiece_below_iff)
  uses (N ++ `branchWh_holds) (N ++ `pieceStage_below_zero)
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "BRANCH_WH_EXACT_FROZEN_TYPE_OWNED_STD3_PASS"

#print axioms Poincare4D.IdealDesign.branchWh_holds
