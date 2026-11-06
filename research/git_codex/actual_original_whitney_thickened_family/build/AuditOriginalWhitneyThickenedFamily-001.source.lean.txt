import OriginalWhitneyThickenedFamilyMain
import Lean

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualOriginalWhitneyThickenedFamily
theorem checked_signed_at : originalWhitneyThickenedAtTarget := actual_original_thickened_corners_at
end Poincare4D.ActualOriginalWhitneyThickenedFamily

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[
    `OriginalWhitneyThickenedAtTarget, `OriginalWhitneyThickenedSelectedTarget,
    `OriginalWhitneyThickenedFamilyTarget, `OriginalWhitneyThickenedFamilyLiteral,
    `OriginalWhitneyThickenedAtCore, `OriginalWhitneyThickenedFamilyAdapter,
    `OriginalWhitneyThickenedFamilyForget, `OriginalWhitneyThickenedNormalization,
    `OriginalWhitneyThickenedFamilyCore, `OriginalWhitneyThickenedFamilyMain,
    `AuditOriginalWhitneyThickenedFamily]
  let ownedSet := owned.foldl (fun (seen : Std.HashSet Name) m => seen.insert m) {}
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalWhitneyThickenedFamily
    if ownedSet.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do
        throwError "Nonstandard owned axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count + 1
      if isPrivateName n then priv := priv + 1
      if n.isInternalDetail then gen := gen + 1
      modules := modules.insert m (modules.getD m 0 + 1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"

  let main := `Poincare4D.ActualOriginalWhitneyThickenedFamily.actual_original_whitney_thickened_family
  let fromWitness := `Poincare4D.ActualOriginalWhitneyThickenedFamily.actual_original_whitney_thickened_family_from_witness
  let forget := `Poincare4D.ActualOriginalWhitneyThickenedFamily.actual_original_whitney_thickened_family_forget
  let pairForget := `Poincare4D.ActualOriginalWhitneyThickenedFamily.actual_original_whitney_thickened_family_pair_forget
  let atProof := `Poincare4D.ActualOriginalWhitneyThickenedFamily.actual_original_thickened_corners_at
  let litProof := `Poincare4D.ActualOriginalWhitneyThickenedFamily.actual_original_whitney_thickened_family_literal
  let namedLiteral := `Poincare4D.ActualOriginalWhitneyThickenedFamily.actual_original_whitney_thickened_family_as_literal
  let oldPair := `Poincare4D.ActualOriginalWhitneyThickenedFamily.actual_original_whitney_thickened_family_old_pair
  let pairRaw := `Poincare4D.ActualOriginalWhitneyThickenedFamily.originalWhitneyThickenedPairTarget
  let pairLiteral := `Poincare4D.ActualOriginalWhitneyThickenedFamily.originalWhitneyThickenedPairLiteralTarget
  let pairIff := `Poincare4D.ActualOriginalWhitneyThickenedFamily.originalWhitneyThickenedPair_contract_iff
  let atRaw := `Poincare4D.ActualOriginalWhitneyThickenedFamily.originalWhitneyThickenedAtTarget
  let rawContracts : Array (Name × Name) := #[
    (main, pairRaw), (atProof, atRaw),
    (fromWitness, `Poincare4D.ActualOriginalWhitneyThickenedFamily.originalWhitneyThickenedFromWitnessTarget),
    (forget, `Poincare4D.ActualOriginalWhitneyThickenedFamily.originalWhitneyThickenedForgetTarget),
    (pairForget, `Poincare4D.ActualOriginalWhitneyThickenedFamily.originalWhitneyThickenedPairForgetTarget)]
  for (producer, raw) in rawContracts do
    let some (.thmInfo pi) := env.find? producer | throwError "Missing actual producer {producer}"
    let some (.defnInfo ri) := env.find? raw | throwError "Missing frozen raw {raw}"
    let levels := pi.levelParams.map Level.param
    unless pi.levelParams.length == ri.levelParams.length && pi.type == mkConst raw levels do
      throwError "Changed exact raw type {producer} {raw}"
    liftIO <| IO.println s!"SUPPLIED {producer} {raw}"

  let some (.defnInfo full) := env.find? pairLiteral | throwError "Missing full literal"
  let some (.thmInfo fi) := env.find? pairIff | throwError "Missing full literal equivalence"
  let some (.thmInfo lp) := env.find? litProof | throwError "Missing full inline producer"
  let some (.thmInfo nl) := env.find? namedLiteral | throwError "Missing named literal producer"
  let some (.thmInfo oi) := env.find? oldPair | throwError "Missing original matched-circle forget"
  unless fi.type == mkApp2 (mkConst `Iff) (mkConst pairRaw) (mkConst pairLiteral) &&
      nl.type == mkConst pairLiteral &&
      oi.type == mkConst `Poincare4D.ActualOriginalSignedWhitneyCorners.originalSignedCornerPairTarget do
    throwError "Changed full literal equivalence or old original target"
  let expected := full.value.instantiateLevelParams full.levelParams (lp.levelParams.map Level.param)
  unless lp.type.isForall && (← liftTermElabM <| Meta.isDefEq lp.type expected) do
    throwError "Changed fully expanded original theorem type"
  liftIO <| IO.println s!"CONTRACT {pairIff} {pairRaw} {pairLiteral}"

  let mainRequired : Array Name := #[
    `Poincare4D.ActualOriginalWhitneyThickenedFamily.originalWhitneyThickenedPairTarget_holds,
    `Poincare4D.ActualOriginalWhitneyThickenedFamily.originalWhitneyThickenedFromWitnessTarget_holds,
    `Poincare4D.ActualOriginalWhitneyThickenedFamily.normalizedRealizedWithThickenedCornerLedger_of_signed,
    `Poincare4D.ActualOriginalWhitneyThickenedFamily.protectedThickenedCornerSphereFamily_of_signed,
    atProof,
    `Poincare4D.ActualOriginalSignedWhitneyCorners.actual_original_signed_whitney_corners,
    `Poincare4D.ActualOriginalSignedPairSquares.originalSignedPairSquaresTarget_holds,
    `Poincare4D.ActualOriginalPairCornerThickening.originalPairCornerThickeningTarget_holds,
    `Poincare4D.ActualNativeWhitneySquareThickening.nativeWhitneySquareThickeningTarget_holds,
    `Poincare4D.CornerThickeningChart.exists_thickening_chart]
  let originalRequired : Array Name := #[
    `Poincare4D.ActualOriginalWhitneyThickenedFamily.originalWhitneyThickenedForgetTarget_holds,
    `Poincare4D.ActualOriginalWhitneyThickenedFamily.originalWhitneyThickenedPairForgetTarget_holds,
    `Poincare4D.ActualOriginalWhitneyThickenedFamily.normalizedRealizedWithThickenedCornerLedger_forget,
    `Poincare4D.ActualOriginalWhitneyThickenedFamily.protectedThickenedCornerSphereFamily_forget,
    `Poincare4D.ActualOriginalWhitneyThickenedFamily.actual_original_thickened_corners_at_forget,
    pairIff]
  let inheritedCoreRuntime : Array Name := #[
    `Lean.Name.anonymous, `Lean.Name.str, `Nat.repr, `List.attachWith, `Array.foldlM]
  let mut seen : Std.HashSet Name := {}
  for phase in [:3] do
    -- Check main suppliers before adding the remaining original consumers or any helper roots.
    let mut stack := if phase == 0 then #[main]
    else if phase == 1 then #[fromWitness, forget, pairForget, oldPair, namedLiteral,
      litProof]
    else rawContracts.flatMap (fun (p, r) => #[p,r]) ++ #[pairIff, pairLiteral, litProof]
    while !stack.isEmpty do
      let n := stack.back!
      stack := stack.pop
      unless seen.contains n do
        seen := seen.insert n
        let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial actual closure {n}"
        if let some imp := Lean.Compiler.getImplementedBy? env n then
          unless inheritedCoreRuntime.contains n do
            throwError "Replaced mathematical closure {n} {imp}"
          liftIO <| IO.println s!"INHERITED_CORE_IMPLEMENTATION {n} {imp}"
        if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
        let vals : Array Expr := match ci with
          | .thmInfo v => #[v.value]
          | .defnInfo v => #[v.value]
          | .opaqueInfo v => #[v.value]
          | _ => #[]
        for e in vals.push ci.type do
          for k in e.getUsedConstants do
            unless seen.contains k do stack := stack.push k
    if phase < 2 then
      let required := if phase == 0 then mainRequired else originalRequired
      for n in required do
        unless seen.contains n do throwError "Missing actual original thickened-family dependency {n}"
        let some i := env.getModuleIdxFor? n | throwError "Missing provider for actual supplier {n}"
        liftIO <| IO.println s!"USES {n}"
        liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
      if phase == 0 then
        liftIO <| IO.println s!"MAIN_CLOSURE {seen.size}"
      else
        liftIO <| IO.println s!"ORIGINAL_CLOSURE {seen.size}"
  liftIO <| IO.println "ACTUAL_ORIGINAL_THICKENED_CORNERS_SAME_ARCS_AND_RETAINED_LABELS"
  liftIO <| IO.println "SAME_ORIGINAL_SQUARES_AND_THICKENINGS_FRAMING_AND_FULL_THEOREM_UNPROVED"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {mainRequired.size + originalRequired.size} EXACT_TARGETS {rawContracts.size} LITERALS 1 STD3 {allowed}"
