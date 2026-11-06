import NativeWhitneyPipingCellAvoidanceCore
import NativeWhitneyPipingCellAvoidanceLiteral
import Lean

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[
    `NativeWhitneyPipingCellAvoidanceTarget, `NativeWhitneyPipingCellAvoidanceLiteral,
    `NativeWhitneyPipingArcFiniteAvoidanceCore, `NativeWhitneyPipingCellAvoidanceCore]
  let mut covered : Std.HashSet Name := {}
  let mut count := 0
  let mut privateCount := 0
  let mut generatedCount := 0
  let importedNames := env.header.moduleNames
  for idx in [:importedNames.size] do
    let modName := importedNames[idx]!
    if owned.contains modName then
      let some data := env.header.moduleData[idx]? | throwError "Missing owned module data {modName}"
      for name in data.constNames do
        let some owner := env.getModuleIdxFor? name | throwError "Missing provider for {name}"
        unless owner.toNat == idx do throwError "Unexpected provider for {name}"
        let some info := env.find? name | throwError "Missing imported declaration {name}"
        let axioms ← collectAxioms name
        unless axioms.all allowed.contains do throwError "Nonstandard owned axioms {name}: {axioms}"
        if info.isAxiom || info.isUnsafe || info.isPartial ||
            (Lean.Compiler.getImplementedBy? env name).isSome then
          throwError "Unaccepted owned declaration {name}"
        covered := covered.insert modName
        count := count + 1
        if isPrivateName name then privateCount := privateCount + 1
        if name.isInternalDetail then generatedCount := generatedCount + 1
        liftIO <| IO.println s!"AUDIT {modName} {name} {axioms}"
  for modName in owned do
    unless covered.contains modName do throwError "Missing owned module {modName}"

  let contracts : Array (Name × Name × Name) := #[
    (`Poincare4D.ActualNativeWhitneyPipingCellAvoidance.nativeWhitneyPipingArcFiniteAvoidanceTarget_holds,
      `Poincare4D.ActualNativeWhitneyPipingCellAvoidance.nativeWhitneyPipingArcFiniteAvoidanceTarget,
      `Poincare4D.ActualNativeWhitneyPipingCellAvoidance.nativeWhitneyPipingArcFiniteAvoidanceTarget_literal),
    (`Poincare4D.ActualNativeWhitneyPipingCellAvoidance.nativeWhitneyPipingCellAvoidanceTarget_holds,
      `Poincare4D.ActualNativeWhitneyPipingCellAvoidance.nativeWhitneyPipingCellAvoidanceTarget,
      `Poincare4D.ActualNativeWhitneyPipingCellAvoidance.nativeWhitneyPipingCellAvoidanceTarget_literal)]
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

  let main := `Poincare4D.ActualNativeWhitneyPipingCellAvoidance.nativeWhitneyPipingCellAvoidanceTarget_holds
  let required : Array Name := #[
    `Poincare4D.ActualNativeWhitneyPipingCellAvoidance.nativeWhitneyPipingArcFiniteAvoidanceTarget_holds,
    `Poincare4D.ActualNativeWhitneyPipingSourceArc.nativeWhitneyPipingSourceArcTarget_holds,
    `Poincare4D.ActualOriginalFiniteMixedPlumbing.mixedPlumbingShrinkTarget_holds,
    `Poincare4D.ActualOriginalClosedMixedPairs.closedMixedPairRecognitionTarget_holds,
    `Poincare4D.ActualOriginalFiniteMixedPlumbing.mixedCell_subset_neighborhood,
    `Poincare4D.ActualOriginalFiniteMixedPlumbing.mixedCell_isCompact,
    `Poincare4D.ActualNativeWhitneyAddedClosedMixedCell.AddedClosedMixedCell.disk_original_preimage,
    `Poincare4D.ActualNativeWhitneyAddedSphereSourceRoom.AddedSphereSourceRoom.room_source_exhaustive,
    `Poincare4D.ActualNativeWhitneyGlobalIntegerTwist.GlobalIntegerTwistData.whole_frontier_fixed]
  let inheritedCoreRuntime : Array Name := #[
    `Lean.Name.anonymous, `Lean.Name.str, `Nat.repr, `List.attachWith, `Array.foldlM]
  let mut seen : Std.HashSet Name := {}
  for phase in [:2] do
    let mut stack := if phase == 0 then #[main]
      else contracts.flatMap (fun (p, r, l) => #[p,r,l])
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
        unless seen.contains dep do throwError "Missing actual controlled piping cell-avoidance dependency {dep}"
        let some idx := env.getModuleIdxFor? dep | throwError "Missing actual provider {dep}"
        liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[idx.toNat]!} {dep}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generatedCount} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {contracts.size} LITERALS {contracts.size} STD3 {allowed}"
