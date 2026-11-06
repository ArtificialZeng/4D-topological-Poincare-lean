import OriginalRelativeLensGeometryMain
import Lean

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[
    `OriginalRelativeLensGeometryTarget, `OriginalRelativeLensGeometryLiteral,
    `OriginalRelativeLensGeometryCore, `OriginalRelativeLensGeometryMain]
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
    (`Poincare4D.ActualOriginalRelativeLensGeometry.originalRelativeLensGeometryTarget_holds,
      `Poincare4D.ActualOriginalRelativeLensGeometry.originalRelativeLensGeometryTarget,
      `Poincare4D.ActualOriginalRelativeLensGeometry.originalRelativeLensGeometryTarget_literal)]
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

  let main := `Poincare4D.ActualOriginalRelativeLensGeometry.originalRelativeLensGeometryTarget_holds
  let consumer := `Poincare4D.ActualOriginalRelativeLensGeometry.exact_raw_original_relative_lens_geometry
  let literal := `Poincare4D.ActualOriginalRelativeLensGeometry.originalRelativeLensGeometryTarget_literal
  let some (.thmInfo mi) := env.find? consumer | throwError "Missing literal consumer {consumer}"
  let some (.thmInfo li) := env.find? literal | throwError "Missing full literal {literal}"
  let levelParams := mi.levelParams.map Level.param
  unless li.levelParams.length == mi.levelParams.length &&
      (← liftTermElabM <| Meta.isDefEq mi.type
        ((li.type.instantiateLevelParams li.levelParams levelParams).getArg! 1)) do
    throwError "Changed literal consumer type {consumer}"
  let used := mi.value.getUsedConstants
  unless used.contains main && used.contains literal do
    throwError "Literal consumer must consume the actual proof and full literal {consumer}"
  liftIO <| IO.println s!"EXACT_LITERAL_CONSUMER {consumer} {main} {literal}"
  let required : Array Name := #[
    `Poincare4D.ActualOriginalQtSafeMatchedWindow.originalQtSafeMatchedWindowTarget_holds,
    `Poincare4D.ActualImmersionSelfPairs.selfPairs,
    `exists_open_between_and_isCompact_closure,
    `DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph,
    `Filter.EventuallyEq.mfderiv_eq,
    `mfderiv_comp,
    `Poincare4D.ActualOriginalRelativeLensDetour.originalRelativeLensDetourTarget_holds,
    `Poincare4D.ManifoldArcRealization.manifoldAmbientWindow,
    `Poincare4D.ActualOriginalQtProtectedAmbientDetour.originalQtProtectedAmbientDetourTarget_holds,
    `Poincare4D.ActualOriginalDiskIsolation.compact_complexLens,
    `Poincare4D.ActualOriginalImmersionCapPair.OriginalImmersionWitness,
    `Poincare4D.ActualOriginalQtPipingMiddleRoom.originalQtPipingMiddleRoomTarget_holds,
    `Poincare4D.ActualOriginalMarkedTorusSmallNormalExclusion.originalMarkedTorusSmallNormalExclusionTarget_holds,
    `Poincare4D.ActualNativeProtectedNormalAxisDetour.nativeProtectedNormalAxisDetourTarget_holds,
    `Poincare4D.ActualCompactChartAmbientExtension.compactChartAmbientExtensionTarget_holds,
    `ContDiffOn.addHaar_image_eq_zero_of_finrank_lt,
    `Diffeomorph.addLipschitzIsotopy,
    `Diffeomorph.contDiff_addLipschitzIsotopy_symm]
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
        unless seen.contains dep do throwError "Missing actual relative-lens geometry dependency {dep}"
        let some idx := env.getModuleIdxFor? dep | throwError "Missing actual provider {dep}"
        liftIO <| IO.println s!"PROVIDER {env.header.modules[idx.toNat]!.module} {dep}"
  liftIO <| IO.println s!"ALL {ownedNames.size} private {privateCount} generated {generatedCount} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {contracts.size} LITERALS {contracts.size} STD3 {allowed}"
