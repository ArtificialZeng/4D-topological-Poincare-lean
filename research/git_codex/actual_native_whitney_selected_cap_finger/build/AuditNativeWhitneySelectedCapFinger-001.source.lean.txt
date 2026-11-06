import NativeWhitneySelectedCapFingerMain
import Lean

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[
    `NativeWhitneySelectedCapFingerTarget, `NativeWhitneySelectedCapFingerLiteral,
    `NativeWhitneySelectedCapFingerCore, `NativeWhitneySelectedCapFingerMain]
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
    (`Poincare4D.ActualNativeWhitneySelectedCapFinger.nativeWhitneySelectedCapFingerTarget_holds,
      `Poincare4D.ActualNativeWhitneySelectedCapFinger.nativeWhitneySelectedCapFingerTarget,
      `Poincare4D.ActualNativeWhitneySelectedCapFinger.nativeWhitneySelectedCapFingerTarget_eq_literal)]
  for (proof, raw, contract) in contracts do
    let some (.thmInfo pi) := env.find? proof | throwError "Missing exact proof {proof}"
    let some (.defnInfo ri) := env.find? raw | throwError "Missing frozen target {raw}"
    let some (.thmInfo ci) := env.find? contract | throwError "Missing exact literal {contract}"
    let levels := pi.levelParams.map Level.param
    unless pi.levelParams.length == ri.levelParams.length &&
        pi.levelParams.length == ci.levelParams.length && pi.type == mkConst raw levels do
      throwError "Changed raw supplier type {proof}"
    let ty := ci.type.instantiateLevelParams ci.levelParams levels
    let literalName := `Poincare4D.ActualNativeWhitneySelectedCapFinger.nativeWhitneySelectedCapFingerLiteral
    let some (.defnInfo di) := env.find? literalName | throwError "Missing expanded literal definition"
    unless ty.isAppOfArity `Eq 3 && ty.getArg! 1 == mkConst raw levels &&
        ty.getArg! 2 == mkConst literalName levels do throwError "Changed exact literal equality {contract}"
    let body := ri.value.instantiateLevelParams ri.levelParams levels
    let expanded := di.value.instantiateLevelParams di.levelParams levels
    unless expanded.isForall && (← liftTermElabM <| Meta.isDefEq body expanded) do
      throwError "Literal differs from frozen target {contract}"
    liftIO <| IO.println s!"SUPPLIED {proof} {raw} LITERAL {contract}"

  let main := `Poincare4D.ActualNativeWhitneySelectedCapFinger.nativeWhitneySelectedCapFingerTarget_holds
  let consumer := `Poincare4D.ActualNativeWhitneySelectedCapFinger.exact_raw_selected_cap_finger
  let literal := `Poincare4D.ActualNativeWhitneySelectedCapFinger.nativeWhitneySelectedCapFingerTarget_eq_literal
  let some (.thmInfo mi) := env.find? consumer | throwError "Missing literal consumer {consumer}"
  let literalDef := `Poincare4D.ActualNativeWhitneySelectedCapFinger.nativeWhitneySelectedCapFingerLiteral
  let some (.defnInfo di) := env.find? literalDef | throwError "Missing full literal body"
  let levelParams := mi.levelParams.map Level.param
  unless mi.type.isForall && di.levelParams.length == mi.levelParams.length &&
      (← liftTermElabM <| Meta.isDefEq mi.type (di.value.instantiateLevelParams di.levelParams levelParams)) do
    throwError "Changed expanded consumer type {consumer}"
  let used := mi.value.getUsedConstants
  unless used.contains main && used.contains literal do
    throwError "Literal consumer must consume the actual proof and full literal {consumer}"
  liftIO <| IO.println s!"EXACT_LITERAL_CONSUMER {consumer} {main} {literal}"
  let required : Array Name := #[
    `Poincare4D.ActualNativePipingSelectedCapRooms.nativePipingSelectedCapRoomsTarget_holds,
    `Poincare4D.ActualNativePipingLensHalfPlaneStrip.nativePipingLensHalfPlaneStripTarget_holds,
    `Poincare4D.ActualNativeWhitneyPipingEndpointNormal.nativeWhitneyPipingEndpointNormalTarget_holds,
    `Poincare4D.ActualNativePipingExitSourceGerm.nativePipingExitSourceGermTarget_holds,
    `Poincare4D.ActualNativePipingStripDifferentialInputs.nativePipingStripDifferentialInputsTarget_holds,
    `Poincare4D.ActualNativePipingMatchedPhysicalStrip.nativePipingMatchedPhysicalStripTarget_holds,
    `Poincare4D.ActualNativePipingEndpointSourceCharts.nativePipingEndpointSourceChartsTarget_holds,
    `Poincare4D.ActualNativePipingSimultaneousWindows.nativePipingSimultaneousWindowsTarget_holds,
    `Poincare4D.ActualNativePipingCompactCapClearance.nativePipingCompactCapClearanceTarget_holds]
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
        unless seen.contains dep do throwError "Missing actual cap-finger dependency {dep}"
        let some idx := env.getModuleIdxFor? dep | throwError "Missing actual provider {dep}"
        liftIO <| IO.println s!"PROVIDER {env.header.modules[idx.toNat]!.module} {dep}"
  liftIO <| IO.println s!"ALL {ownedNames.size} private {privateCount} generated {generatedCount} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {contracts.size} LITERALS {contracts.size} STD3 {allowed}"
