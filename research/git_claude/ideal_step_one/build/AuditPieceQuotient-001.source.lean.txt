import PieceQuotient
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.PieceQuotient
  let B := `Poincare4D.BingShrinking
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`PieceQuotientTarget, `PieceQuotient]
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
  let p := N ++ `pieceQuotient_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `pieceQuotientTarget) do throwError "{p} does not have the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  -- consumed declarations come from their true modules
  for (n, m) in #[
      (B ++ `DefiningSequenceData, `DefiningSequence),
      (B ++ `ShrinksInside, `DefiningSequence),
      (B ++ `NearHomeomorphismRel, `RelativeBing),
      (B ++ `SupportedIn, `Localization),
      (B ++ `restrictPiece, `Localization),
      (B ++ `nearHomeomorphismRel_restrictPiece, `DesignCompactCore),
      (B ++ `DefiningSequenceData.shift, `DesignCoreBoundary),
      (B ++ `isClosedMap_of_modulus, `DesignProperQuotient),
      (B ++ `exists_homeomorph_glue_rel, `DesignAmbientEquivalence),
      (B ++ `Whitehead.exists_finiteCollapse, `DesignQuotient),
      (B ++ `Whitehead.connectedComponentIn_iUnion_subset, `DesignTree)] do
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
  uses (N ++ `pieceQuotient_holds) (N ++ `exists_pieceQuotient)
  uses (N ++ `pieceQuotient_holds) (N ++ `definingSequenceData_of_pieceSystem)
  uses (N ++ `pieceQuotient_holds) (N ++ `IsPieceSystem.fibre_eq_component)
  uses (N ++ `pieceQuotient_holds) (N ++ `exists_homeomorph_of_pieceQuotient)
  uses (N ++ `exists_homeomorph_of_pieceQuotient) (B ++ `nearHomeomorphismRel_restrictPiece)
  uses (N ++ `exists_homeomorph_of_pieceQuotient) (N ++ `shrinksInside_closure)
  uses (N ++ `pieceQuotient_holds) (N ++ `IsPieceSystem.forall_samePiece_iff)
  uses (N ++ `exists_homeomorph_of_pieceQuotient) (B ++ `exists_homeomorph_glue_rel)
  uses (N ++ `exists_pieceQuotient) (N ++ `isClosedMap_of_lowerBound)
  uses (N ++ `isClosedMap_of_lowerBound) (B ++ `isClosedMap_of_modulus)
  uses (N ++ `exists_depthCollapse) (B ++ `Whitehead.exists_finiteCollapse)
  uses (N ++ `IsPieceSystem.fibre_eq_component) (N ++ `isPreconnected_iInter_nat)
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "PIECE_QUOTIENT_EXACT_FROZEN_TYPE_OWNED_STD3_PASS"

#print axioms Poincare4D.PieceQuotient.pieceQuotient_holds
