import PieceSmall
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.PieceSmall
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`PieceSmallTarget, `PieceSmall]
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
  let p := N ++ `pieceSmall_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `pieceSmallTarget) do throwError "{p} does not have the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  let some tidx := env.getModuleIdxFor? (N ++ `pieceSmallTarget) | throwError "Missing target"
  unless env.header.moduleNames[tidx.toNat]! == `PieceSmallTarget do throwError "Target not in the frozen module"
  for (n, m) in #[
      (`Poincare4D.PieceQuotient.IsPieceSystem, `PieceQuotientTarget),
      (`Poincare4D.PieceQuotient.SamePiece, `PieceQuotientTarget),
      (`Poincare4D.PieceQuotient.pieceStage, `PieceQuotientTarget)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing consumed declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "PIECE_SMALL_EXACT_FROZEN_TYPE_OWNED_STD3_PASS"

#print axioms Poincare4D.PieceSmall.pieceSmall_holds
