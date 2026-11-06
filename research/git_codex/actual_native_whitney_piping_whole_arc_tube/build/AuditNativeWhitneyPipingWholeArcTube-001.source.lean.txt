import NativeWhitneyPipingWholeArcTubeCore
import NativeWhitneyPipingWholeArcTubeLiteral
import Lean

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[
    `NativeWhitneyPipingWholeArcTubeTarget, `NativeWhitneyPipingWholeArcTubeLiteral,
    `NativeWhitneyPipingWholeArcTubeCore]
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

  let contracts : Array (Name × Name × Name × Name) := #[
    (`Poincare4D.ActualNativeWhitneyPipingWholeArcTube.nativeWholeArcTubeTarget_holds,`Poincare4D.ActualNativeWhitneyPipingWholeArcTube.nativeWholeArcTubeTarget,
      `Poincare4D.ActualNativeWhitneyPipingWholeArcTube.nativeWholeArcTubeLiteral,`Poincare4D.ActualNativeWhitneyPipingWholeArcTube.nativeWholeArcTube_literal_exact),
    (`Poincare4D.ActualNativeWhitneyPipingWholeArcTube.nativeWhitneyPipingWholeArcTubeTarget_holds,`Poincare4D.ActualNativeWhitneyPipingWholeArcTube.nativeWhitneyPipingWholeArcTubeTarget,
      `Poincare4D.ActualNativeWhitneyPipingWholeArcTube.nativeWhitneyPipingWholeArcTubeLiteral,`Poincare4D.ActualNativeWhitneyPipingWholeArcTube.nativeWhitneyPipingWholeArcTube_literal_exact)]
  for (proof, raw, literal, exact) in contracts do
    let some (.thmInfo pi) := env.find? proof | throwError "Missing actual proof {proof}"
    let some (.defnInfo ri) := env.find? raw | throwError "Missing frozen target {raw}"
    let some (.defnInfo li) := env.find? literal | throwError "Missing frozen literal {literal}"
    let some (.thmInfo ci) := env.find? exact | throwError "Missing literal equality {exact}"
    let levels := pi.levelParams.map Level.param
    unless pi.levelParams.length == ri.levelParams.length &&
        pi.levelParams.length == li.levelParams.length &&
        pi.levelParams.length == ci.levelParams.length && pi.type == mkConst raw levels do
      throwError "Changed raw supplier type {proof}"
    let ty := ci.type.instantiateLevelParams ci.levelParams levels
    unless ty.isAppOfArity `Eq 3 && ty.getArg! 1 == mkConst literal levels &&
        ty.getArg! 2 == mkConst raw levels do
      throwError "Changed inline literal equality {exact}"
    let body := ri.value.instantiateLevelParams ri.levelParams levels
    let expanded := li.value.instantiateLevelParams li.levelParams levels
    unless expanded.isForall && (← liftTermElabM <| Meta.isDefEq body expanded) do
      throwError "Literal differs from frozen target {literal}"
    liftIO <| IO.println s!"SUPPLIED {proof} {raw} LITERAL {literal}"
  let main := `Poincare4D.ActualNativeWhitneyPipingWholeArcTube.nativeWhitneyPipingWholeArcTubeTarget_holds
  let required : Array Name := #[
    `Poincare4D.ActualNativeWhitneyPipingWholeArcTube.nativeWholeArcTubeTarget_holds,
    `Poincare4D.ActualNativeWhitneyPipingWholeArcTube.interval_saturation,
    `Poincare4D.ActualNativeWhitneyPipingWholeArcTube.nativeWorkingInclusionChart,
    `Poincare4D.NativeInteriorWorkingRegion.nativeFiniteWorkingRegionTarget_holds,
    `Poincare4D.NativeInteriorWorkingRegion.nativeWorkingLift,
    `Poincare4D.NativeInteriorWorkingRegion.native_working_map_smooth,
    `Poincare4D.NativeInteriorWorkingRegion.native_interior_inclusion_localDiffeomorph,
    `Poincare4D.RegularEmbeddedArcTube.exists_closed_tube_around_regular_arc,
    `Poincare4D.ActualOriginalDiskIsolation.compact_complexLens,
    `ContDiffBump.one_of_mem_closedBall,
    `Filter.EventuallyEq.mfderiv_eq,
    `closure_Ico]
  let inheritedCoreRuntime : Array Name := #[
    `Lean.Name.anonymous, `Lean.Name.str, `Nat.repr, `List.attachWith, `Array.foldlM]
  let mut seen : Std.HashSet Name := {}
  for phase in [:2] do
    let mut stack := if phase == 0 then #[main]
      else contracts.flatMap (fun (p, r, l, e) => #[p,r,l,e])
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
        unless seen.contains dep do throwError "Missing actual whole arc tube dependency {dep}"
        let some idx := env.getModuleIdxFor? dep | throwError "Missing actual provider {dep}"
        liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[idx.toNat]!} {dep}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generatedCount} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {contracts.size} LITERALS {contracts.size} STD3 {allowed}"
