import OriginalWhitneyJointFramedFamilyMain
import Lean

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[
    `OriginalWhitneyJointFramedFamilyTarget,
    `OriginalWhitneyJointFramedFamilyLiteral,
    `OriginalWhitneyJointFramedAtCore,
    `OriginalWhitneyJointFramedFamilyAdapter,
    `OriginalWhitneyJointFramedNormalization,
    `OriginalWhitneyJointFramedFamilyCore,
    `OriginalWhitneyJointFramedFamilyMain]
  let mut ownedNames : Array Name := #[]
  let mut privateCount := 0
  let mut generatedCount := 0
  for modName in owned do
    let some idx := env.getModuleIdx? modName | throwError "Missing owned module {modName}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing owned module data {modName}"
    if data.constNames.isEmpty then throwError "No owned declarations in {modName}"
    for name in data.constNames do
      unless (env.getModuleIdxFor? name).map (·.toNat) == some idx.toNat do
        throwError "Changed declaration origin {modName} {name}"
      let some info := env.find? name | throwError "Missing owned declaration {name}"
      if info.isAxiom || info.isUnsafe || info.isPartial ||
          (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Unaccepted owned declaration {name}"
      let axioms ← collectAxioms name
      unless axioms.all allowed.contains do throwError "Nonstandard owned axioms {name}: {axioms}"
      ownedNames := ownedNames.push name
      if isPrivateName name then privateCount := privateCount + 1
      if name.isInternalDetail then generatedCount := generatedCount + 1
      liftIO <| IO.println s!"AUDIT {modName} {name} {axioms}"
  let main := `Poincare4D.ActualOriginalWhitneyJointFramedFamily.actual_original_whitney_joint_framed_family
  let pairRaw := `Poincare4D.ActualOriginalWhitneyJointFramedFamily.originalWhitneyJointFramedPairTarget
  let pairLiteral := `Poincare4D.ActualOriginalWhitneyJointFramedFamily.originalWhitneyJointFramedPairLiteralTarget
  let pairIff := `Poincare4D.ActualOriginalWhitneyJointFramedFamily.originalWhitneyJointFramedPair_contract_iff
  let atProof := `Poincare4D.ActualOriginalWhitneyJointFramedFamily.actual_original_joint_framed_at
  let atRaw := `Poincare4D.ActualOriginalWhitneyJointFramedFamily.originalWhitneyJointFramedAtTarget
  let litProof := `Poincare4D.ActualOriginalWhitneyJointFramedFamily.actual_original_whitney_joint_framed_family_literal
  let namedLiteral := `Poincare4D.ActualOriginalWhitneyJointFramedFamily.actual_original_whitney_joint_framed_family_as_literal
  let contracts : Array (Name × Name) := #[(main,pairRaw),(atProof,atRaw)]
  for (proof, raw) in contracts do
    let some (.thmInfo pi) := env.find? proof | throwError "Missing exact proof {proof}"
    let some (.defnInfo ri) := env.find? raw | throwError "Missing frozen target {raw}"
    let levels := pi.levelParams.map Level.param
    unless pi.levelParams.length == ri.levelParams.length && pi.type == mkConst raw levels do
      throwError "Changed raw supplier type {proof}"
    liftIO <| IO.println s!"SUPPLIED {proof} {raw}"
  let some (.defnInfo full) := env.find? pairLiteral | throwError "Missing full literal"
  let some (.thmInfo fi) := env.find? pairIff | throwError "Missing full literal equivalence"
  let some (.thmInfo lp) := env.find? litProof | throwError "Missing inline producer"
  let some (.thmInfo nl) := env.find? namedLiteral | throwError "Missing named literal supplier"
  unless fi.type == mkApp2 (mkConst `Iff) (mkConst pairRaw) (mkConst pairLiteral) &&
      nl.type == mkConst pairLiteral do
    throwError "Changed literal equivalence or named consumer type"
  let expected := full.value.instantiateLevelParams full.levelParams (lp.levelParams.map Level.param)
  unless lp.type.isForall && (← liftTermElabM <| Meta.isDefEq lp.type expected) do
    throwError "Changed complete original literal consumer"
  liftIO <| IO.println s!"CONTRACT {pairIff} {pairRaw} {pairLiteral}"
  let required : Array Name := #[
    `Poincare4D.ActualOriginalWhitneyJointFramedFamily.originalWhitneyJointFramedPairTarget_holds,
    `Poincare4D.ActualOriginalWhitneyJointFramedFamily.normalizedRealizedWithJointFramedLedger_of_thickened,
    `Poincare4D.ActualOriginalWhitneyJointFramedFamily.protectedJointFramedSphereFamily_of_thickened,
    atProof,
    `Poincare4D.ActualOriginalWhitneyThickenedFamily.actual_original_whitney_thickened_family,
    `Poincare4D.ActualNativeWhitneyFramedReplacementFromPair.nativeWhitneyJointFramedReplacementFromPairTarget_holds]
  let inheritedCoreRuntime : Array Name := #[
    `Lean.Name.anonymous, `Lean.Name.str, `Nat.repr, `List.attachWith, `Array.foldlM]
  let mut seen : Std.HashSet Name := {}
  for phase in [:2] do
    let mut stack := if phase == 0 then #[main]
      else (contracts.flatMap (fun (p, r) => #[p,r])) ++ #[pairIff,pairLiteral,litProof,namedLiteral] ++ ownedNames
    while !stack.isEmpty do
      let name := stack.back!
      stack := stack.pop
      unless seen.contains name do
        seen := seen.insert name
        let some info := env.find? name | throwError "Unknown closure declaration {name}"
        if info.isUnsafe || info.isPartial then throwError "Unsafe/partial closure {name}"
        if let some imp := Lean.Compiler.getImplementedBy? env name then
          unless inheritedCoreRuntime.contains name do throwError "Replaced closure {name} {imp}"
          liftIO <| IO.println s!"INHERITED_CORE_IMPLEMENTATION {name} {imp}"
        if info.isAxiom && !allowed.contains name then throwError "Nonstandard closure axiom {name}"
        let values : Array Expr := match info with
          | .thmInfo v => #[v.value]
          | .defnInfo v => #[v.value]
          | .opaqueInfo v => #[v.value]
          | _ => #[]
        for expr in values.push info.type do
          for dep in expr.getUsedConstants do
            unless seen.contains dep do stack := stack.push dep
    if phase == 0 then
      for dep in required do
        unless seen.contains dep do throwError "Missing actual original joint family supplier {dep}"
        let some idx := env.getModuleIdxFor? dep | throwError "Missing actual provider {dep}"
        liftIO <| IO.println s!"PROVIDER {env.header.modules[idx.toNat]!.module} {dep}"
  liftIO <| IO.println s!"ALL {ownedNames.size} private {privateCount} generated {generatedCount} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {contracts.size} LITERALS 1 STD3 {allowed}"
