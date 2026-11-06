import OriginalSignedCornerMain
import Lean

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualOriginalSignedWhitneyCorners
theorem checked_signed_at : originalSignedCornerAtTarget := actual_original_signed_corners_at
end Poincare4D.ActualOriginalSignedWhitneyCorners

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[
    `OriginalSignedCornerAtTarget, `OriginalSignedCornerAtLiteral, `OriginalSignedCornerAtCore,
    `OriginalSignedCornerFamilyTarget, `OriginalSignedCornerFamilyAdapter, `OriginalSignedCornerFamilyForget,
    `OriginalSignedWhitneyCornersTarget, `OriginalSignedCornerLiteral, `OriginalSignedCornerNormalization,
    `OriginalSignedCornerCore, `OriginalSignedCornerMain, `AuditOriginalSignedWhitneyCorners]
  let ownedSet := owned.foldl (fun (seen : Std.HashSet Name) m => seen.insert m) {}
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalSignedWhitneyCorners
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

  let main := `Poincare4D.ActualOriginalSignedWhitneyCorners.actual_original_signed_whitney_corners
  let fromWitness := `Poincare4D.ActualOriginalSignedWhitneyCorners.actual_original_signed_whitney_corners_from_witness
  let forget := `Poincare4D.ActualOriginalSignedWhitneyCorners.actual_original_signed_whitney_corners_forget
  let pairForget := `Poincare4D.ActualOriginalSignedWhitneyCorners.actual_original_signed_whitney_corners_pair_forget
  let atProof := `Poincare4D.ActualOriginalSignedWhitneyCorners.actual_original_signed_corners_at
  let litProof := `Poincare4D.ActualOriginalSignedWhitneyCorners.actual_original_signed_whitney_corners_literal
  let namedLiteral := `Poincare4D.ActualOriginalSignedWhitneyCorners.actual_original_signed_whitney_corners_as_literal
  let oldPair := `Poincare4D.ActualOriginalSignedWhitneyCorners.actual_original_signed_whitney_corners_old_pair
  let pairRaw := `Poincare4D.ActualOriginalSignedWhitneyCorners.originalSignedCornerPairTarget
  let pairLiteral := `Poincare4D.ActualOriginalSignedWhitneyCorners.originalSignedCornerPairLiteralTarget
  let pairIff := `Poincare4D.ActualOriginalSignedWhitneyCorners.originalSignedCornerPair_contract_iff
  let atRaw := `Poincare4D.ActualOriginalSignedWhitneyCorners.originalSignedCornerAtTarget
  let atIff := `Poincare4D.ActualOriginalSignedWhitneyCorners.originalSignedCornerAt_exact
  let rawContracts : Array (Name × Name) := #[
    (main, pairRaw), (atProof, atRaw),
    (fromWitness, `Poincare4D.ActualOriginalSignedWhitneyCorners.originalSignedCornerFromWitnessTarget),
    (forget, `Poincare4D.ActualOriginalSignedWhitneyCorners.originalSignedCornerForgetTarget),
    (pairForget, `Poincare4D.ActualOriginalSignedWhitneyCorners.originalSignedCornerPairForgetTarget)]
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
      oi.type == mkConst `Poincare4D.ActualOriginalMatchedWhitneyCircle.originalMatchedCirclePairTarget do
    throwError "Changed full literal equivalence or old original target"
  let expected := full.value.instantiateLevelParams full.levelParams (lp.levelParams.map Level.param)
  unless lp.type.isForall && (← liftTermElabM <| Meta.isDefEq lp.type expected) do
    throwError "Changed fully expanded original theorem type"
  liftIO <| IO.println s!"CONTRACT {pairIff} {pairRaw} {pairLiteral}"

  let some (.thmInfo ai) := env.find? atIff | throwError "Missing at-level literal equivalence"
  let some (.defnInfo ar) := env.find? atRaw | throwError "Missing at-level raw"
  let levels := ai.levelParams.map Level.param
  unless ai.type.isAppOfArity `Iff 2 && ai.type.getArg! 0 == mkConst atRaw levels &&
      (ai.type.getArg! 1).isForall &&
      (← liftTermElabM <| Meta.isDefEq (ar.value.instantiateLevelParams ar.levelParams levels) (ai.type.getArg! 1)) do
    throwError "Changed original at-level inline contract"
  liftIO <| IO.println s!"CONTRACT {atIff} {atRaw} inline"

  let mainRequired : Array Name := #[
    `Poincare4D.ActualOriginalSignedWhitneyCorners.originalSignedCornerPairTarget_holds,
    `Poincare4D.ActualOriginalSignedWhitneyCorners.originalSignedCornerFromWitnessTarget_holds,
    `Poincare4D.ActualOriginalSignedWhitneyCorners.normalizedRealizedWithSignedCornerLedger_of_matched,
    `Poincare4D.ActualOriginalSignedWhitneyCorners.protectedSignedCornerSphereFamily_of_matched,
    atProof,
    `Poincare4D.ActualRetainedWhitneyCorners.actual_retained_signed_corner_pair,
    `Poincare4D.ActualRetainedWhitneyCorners.actual_retained_corners_from_mixed,
    `Poincare4D.ActualRetainedWhitneyCorners.actual_native_corner_velocities,
    `Poincare4D.ActualRetainedWhitneyCorners.actual_native_mixed_from_coefficient,
    `Poincare4D.ActualOriginalMatchedWhitneyCircle.actual_original_matched_whitney_circle,
    `Poincare4D.ActualMatchedWhitneyBoundary.actual_matched_sheet_whitney_circle]
  let originalRequired : Array Name := #[
    `Poincare4D.ActualOriginalSignedWhitneyCorners.originalSignedCornerForgetTarget_holds,
    `Poincare4D.ActualOriginalSignedWhitneyCorners.originalSignedCornerPairForgetTarget_holds,
    `Poincare4D.ActualOriginalSignedWhitneyCorners.normalizedRealizedWithSignedCornerLedger_forget,
    `Poincare4D.ActualOriginalSignedWhitneyCorners.protectedSignedCornerSphereFamily_forget,
    pairIff]
  let inheritedCoreRuntime : Array Name := #[
    `Lean.Name.anonymous, `Lean.Name.str, `Nat.repr, `List.attachWith, `Array.foldlM]
  let mut seen : Std.HashSet Name := {}
  for phase in [:3] do
    -- Check main suppliers before adding the remaining original consumers or any helper roots.
    let mut stack := if phase == 0 then #[main]
    else if phase == 1 then #[fromWitness, forget, pairForget, oldPair, namedLiteral,
      litProof]
    else rawContracts.flatMap (fun (p, r) => #[p,r]) ++ #[atIff, pairIff, pairLiteral, litProof]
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
        unless seen.contains n do throwError "Missing actual original matched-circle dependency {n}"
        let some i := env.getModuleIdxFor? n | throwError "Missing provider for actual supplier {n}"
        liftIO <| IO.println s!"USES {n}"
        liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
      if phase == 0 then
        liftIO <| IO.println s!"MAIN_CLOSURE {seen.size}"
      else
        liftIO <| IO.println s!"ORIGINAL_CLOSURE {seen.size}"
  liftIO <| IO.println "ACTUAL_ORIGINAL_SIGNED_CORNERS_SAME_ARCS_AND_RETAINED_LABELS"
  liftIO <| IO.println "SAME_ORIGINAL_CIRCLE_AND_NATIVE_CORNERS_FRAMING_AND_FULL_THEOREM_UNPROVED"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {mainRequired.size + originalRequired.size} EXACT_TARGETS {rawContracts.size} LITERALS 2 STD3 {allowed}"
