import NativeWhitneyJointCapLedgerCore
import NativeWhitneyJointCapLedgerLiteral
import Lean

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[
    `NativeWhitneyJointCapLedgerTarget, `NativeWhitneyJointCapLedgerLiteral,
    `NativeWhitneyJointCapLedgerCore]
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
  let contracts : Array (Name × Name × Name) := #[
    (`Poincare4D.ActualNativeWhitneyJointGeneralPosition.nativeWhitneyJointCapLedgerTarget_holds,
      `Poincare4D.ActualNativeWhitneyJointGeneralPosition.nativeWhitneyJointCapLedgerTarget,
      `Poincare4D.ActualNativeWhitneyJointGeneralPosition.nativeWhitneyJointCapLedgerTarget_literal)]
  for (proof, raw, contract) in contracts do
    let some (.thmInfo pi) := env.find? proof | throwError "Missing exact proof {proof}"
    let some (.defnInfo ri) := env.find? raw | throwError "Missing frozen target {raw}"
    let some (.thmInfo ci) := env.find? contract | throwError "Missing exact literal {contract}"
    let levels := pi.levelParams.map Level.param
    unless pi.levelParams.length == ri.levelParams.length &&
        pi.levelParams.length == ci.levelParams.length && pi.type == mkConst raw levels do
      throwError "Changed raw supplier type {proof}"
    let ty := ci.type.instantiateLevelParams ci.levelParams levels
    unless ty.isAppOfArity `Iff 2 && ty.getArg! 0 == mkConst raw levels &&
        (ty.getArg! 1).isForall do throwError "Changed inline literal shape {contract}"
    let body := ri.value.instantiateLevelParams ri.levelParams levels
    unless (← liftTermElabM <| Meta.isDefEq body (ty.getArg! 1)) do
      throwError "Literal differs from frozen target {contract}"
    liftIO <| IO.println s!"SUPPLIED {proof} {raw} LITERAL {contract}"

  let main := `Poincare4D.ActualNativeWhitneyJointGeneralPosition.nativeWhitneyJointCapLedgerTarget_holds
  let required : Array Name := #[
    `Poincare4D.ActualCrossFiniteOpenControls.finiteFixedSheetsFiniteOpenControlsTarget_holds,
    `Poincare4D.ActualNativeWhitneyTwistSelfPairs.nativeWhitneyTwistSelfPairsTarget_holds,
    `Poincare4D.ActualNativeWhitneyCapSphereTransport.nativeWhitneyCapSphereTransportTarget_holds,
    `Poincare4D.ActualOriginalMixedTransversality.originalMixedTransportTarget_holds,
    `Poincare4D.ActualOriginalMixedTransversality.finite_plane_mixed_coincidences,
    `Poincare4D.ActualFixedSheetTransverseStep.finite_original_mixed_coincidences,
    `Poincare4D.ActualTargetCurveRankExclusion.target_curve_disjoint_of_native_mixed,
    `Poincare4D.ActualCollaredFiniteHits.replacement_eq_outside,
    `Poincare4D.ActualOriginalDiskIsolation.compact_complexLens,
    `Poincare4D.ActualNativeWhitneyGlobalIntegerTwist.GlobalIntegerTwistData.added_finite,
    `Poincare4D.ActualControlledBoundarySelfCleaning.boundaryCircle_covers,
    `Poincare4D.ActualNativeWhitneyAddedClosedMixedCell.AddedClosedMixedCell.disk_original_preimage]
  let inheritedCoreRuntime : Array Name := #[
    `Lean.Name.anonymous, `Lean.Name.str, `Nat.repr, `List.attachWith, `Array.foldlM]
  let mut seen : Std.HashSet Name := {}
  for phase in [:2] do
    let mut stack := if phase == 0 then #[main]
      else (contracts.flatMap (fun (p, r, l) => #[p,r,l])) ++ ownedNames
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
        unless seen.contains dep do throwError "Missing actual joint cap ledger dependency {dep}"
        let some idx := env.getModuleIdxFor? dep | throwError "Missing actual provider {dep}"
        liftIO <| IO.println s!"PROVIDER {env.header.modules[idx.toNat]!.module} {dep}"
  liftIO <| IO.println s!"ALL {ownedNames.size} private {privateCount} generated {generatedCount} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {contracts.size} LITERALS {contracts.size} STD3 {allowed}"
