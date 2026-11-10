import Section10SkeletonR2
import Lean

/-!
Throwing R2 all-owned audit. Original theorem INCOMPLETE.
No geometric node or unconditional theorem follows from this safety/type audit.
R1 files and declarations are imported, never rewritten.
-/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`Section10ControlR2, `Section10PairingR2,
    `Section10GeometryR2, `Section10SkeletonTargetR2, `Section10SkeletonR2]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut owned : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let names := env.header.moduleData[i]!.constNames
        if names.isEmpty then throwError "Empty R2 module {m}"
        owned := owned ++ names
    unless found do throwError "Missing R2 module {m}"
  if owned.isEmpty then throwError "Vacuous R2 enumeration"
  let forbidden := `Poincare4D.Section10Skeleton.MiddleTowers
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Axiom/unsafe/partial/implementedBy {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
    let usedType := ci.type.getUsedConstants
    let usedBody := match ci with
      | .defnInfo v => v.value.getUsedConstants
      | .thmInfo v => v.value.getUsedConstants
      | _ => #[]
    if (usedType ++ usedBody).any (fun c => forbidden.isPrefixOf c) then
      throwError "R2 incorrectly imports R1's too-strong MiddleTowers: {n}"
  let ns := `Poincare4D.Section10SkeletonR2
  for short in #[`H1TargetR2, `H2TargetR2, `H3TargetR2, `H4TargetR2,
      `H5TargetR2, `H6TargetR2, `H7TargetR2, `H8TargetR2,
      `OwnH7TargetR2, `OwnH8TargetR2, `H9TargetR2] do
    let n := ns ++ short
    unless owned.contains n do throwError "Node not enumerated {n}"
    let some (.defnInfo ci) := env.find? n | throwError "Node not a definition {n}"
    let some idx := env.getModuleIdxFor? n | throwError "Missing module {n}"
    let m := env.header.moduleNames[idx.toNat]!
    unless m == `Section10SkeletonTargetR2 do throwError "Wrong target module {n}: {m}"
    logInfo m!"NODE_R2 {n} MODULE {m}\nTYPE {ci.type}\nSTATEMENT {ci.value}"
  for (a,b) in #[
      (`H5TargetR2, `ReturnedHandlesR2), (`H6TargetR2, `WhitneyActionR2)] do
    let some ci := env.find? (ns ++ a) | throwError "Missing dependency target {a}"
    unless ci.type.getUsedConstants.contains (ns ++ b) do
      throwError "Lost chosen witness in {a}: {b}"
  for short in #[`ReturnedHandlesR2, `ChosenReturnR2] do
    let some ci := env.find? (ns ++ short) | throwError "Missing chosen record {short}"
    match ci.type.getForallBody with
    | .sort (.succ _) => pure ()
    | _ => throwError "Chosen record is not Type-level {short}"
  for (a,b) in #[
      (ns ++ `AIndexR2, `ConnectedComponents),
      (ns ++ `SignedIntersectionsR2.intersectionMap, ns ++ `SignedIntersectionsR2.entry),
      (ns ++ `SignedIntersectionsR2.Nonsingular, ns ++ `SignedIntersectionsR2.intersectionMap),
      (ns ++ `SignedIntersectionsR2.ExchangedBoundaryIdentificationTargetR2,
        `Poincare4D.Section10Skeleton.Relative23.boundary),
      (ns ++ `WhitneyActionR2.removed, ns ++ `WhitneyActionR2.movedTrace),
      (ns ++ `WhitneyActionR2.added, ns ++ `WhitneyActionR2.movedTrace)] do
    let some (.defnInfo ci) := env.find? a | throwError "Missing definition {a}"
    unless ci.value.getUsedConstants.contains b do throwError "Missing concrete dependency {a}: {b}"
  for (a,b) in #[
      (`closedTailControl_of_bufferR2, `Poincare4D.Section10Skeleton.ImprovedEnds.control),
      (`action_moves_B_intersectionR2, ns ++ `WhitneyActionR2.offB),
      (`H7_to_H8R2, `Poincare4D.Section10Skeleton.H7_to_H8),
      (`ownH7_to_ownH8R2, `Poincare4D.Section10Skeleton.ownH7_to_ownH8),
      (`ownH8_to_H9R2, `Poincare4D.Section10Skeleton.ownH8_to_H9),
      (`ownH7_to_H9R2, `Poincare4D.Section10Skeleton.ownH7_to_H9)] do
    let some (.thmInfo ci) := env.find? (ns ++ a) | throwError "Missing lemma {a}"
    unless ci.value.getUsedConstants.contains b do throwError "Missing actual supplier {a}: {b}"
  liftIO <| IO.println s!"R2_ALL_OWNED_COUNT {owned.size}"
  liftIO <| IO.println "SECTION10_R2_ALL_OWNED_SAFE_STD3_PASS"
  liftIO <| IO.println "NO_NODE_PROVED; SUPPLIER_CONTRACTS_OPEN; ORIGINAL_THEOREM_INCOMPLETE"

#print axioms Poincare4D.Section10SkeletonR2.closedTailControl_of_bufferR2
#print axioms Poincare4D.Section10SkeletonR2.bufferedControlsR2
#print axioms Poincare4D.Section10SkeletonR2.intersectionMap_applyR2
#print axioms Poincare4D.Section10SkeletonR2.action_moves_B_intersectionR2
#print axioms Poincare4D.Section10SkeletonR2.ownH7_to_H9R2
