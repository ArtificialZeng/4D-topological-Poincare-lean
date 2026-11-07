import OriginalQtCapFingerSphereQtWindowMain
import Lean

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[
    `OriginalQtCapFingerSphereQtWindowTarget, `OriginalQtCapFingerSphereQtWindowLiteral,
    `OriginalQtCapFingerSphereQtWindowArcAux, `OriginalQtCapFingerSphereQtWindowTransport, `OriginalQtCapFingerSphereQtWindowDetour,
    `OriginalQtCapFingerSphereQtWindowCore, `OriginalQtCapFingerSphereQtWindowMain]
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
    (`Poincare4D.ActualOriginalQtCapFingerSphereQtWindow.originalQtCapFingerSphereQtWindowTarget_holds,
      `Poincare4D.ActualOriginalQtCapFingerSphereQtWindow.originalQtCapFingerSphereQtWindowTarget,
      `Poincare4D.ActualOriginalQtCapFingerSphereQtWindow.originalQtCapFingerSphereQtWindowTarget_literal)]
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

  let consumers : Array Name := #[
    `Poincare4D.ActualOriginalQtCapFingerSphereQtWindow.exact_raw_original_qt_cap_finger_sphere_qt_window]
  for i in [:contracts.size] do
    let (proof, _, literal) := contracts[i]!
    let consumer := consumers[i]!
    let some (.thmInfo mi) := env.find? consumer | throwError "Missing literal consumer {consumer}"
    let some (.thmInfo li) := env.find? literal | throwError "Missing full literal {literal}"
    let levelParams := mi.levelParams.map Level.param
    unless li.levelParams.length == mi.levelParams.length &&
        (← liftTermElabM <| Meta.isDefEq mi.type
          ((li.type.instantiateLevelParams li.levelParams levelParams).getArg! 1)) do
      throwError "Changed literal consumer type {consumer}"
    let used := mi.value.getUsedConstants
    unless used.contains proof && used.contains literal do
      throwError "Literal consumer must consume the actual proof and full literal {consumer}"
    liftIO <| IO.println s!"EXACT_LITERAL_CONSUMER {consumer} {proof} {literal}"
  let originalWindow := `Poincare4D.ActualOriginalQtCapFingerSphereQtWindow.originalQtCapFingerSphereQtWindowTarget_holds
  let punctured := `Poincare4D.ActualOriginalQtCapFingerPuncturedRoom.originalQtCapFingerPuncturedRoomTarget_holds
  let arc := `Poincare4D.ActualOriginalQtCapFingerSphereQtWindow.sphere_safe_fresh_piping_arc_of_punctured_room
  let detour := `Poincare4D.ActualOriginalQtCapFingerSphereQtWindow.sphere_qt_tail_of_enhanced_arc
  let transport := `Poincare4D.ActualOriginalQtCapFingerSphereQtWindow.terminal_transport_of_protected_detour
  let complementary := `Poincare4D.ActualOriginalQtProtectedCapFinger.complementary_of_cap_hit_germ
  let checkedReadPairs : Array (Name × Name) := #[
    (originalWindow, punctured), (originalWindow, arc), (originalWindow, detour),
    (originalWindow, `IsLocalDiffeomorphAt.isInteriorPoint_iff),
    (arc, `Poincare4D.ActualNativeWhitneyPipingCellAvoidance.nativeWhitneyPipingArcFiniteAvoidanceTarget_holds),
    (arc, `Poincare4D.ActualNativeCapFingerSurvivorRoom.nativeCapFingerSurvivorRightTangentTarget_holds),
    (arc, complementary),
    (arc, `Poincare4D.ActualOriginalDiskIsolation.compact_complexLens),
    (arc, `Poincare4D.CollarFillingInsertion.lens_frontier_iff),
    (detour, `Poincare4D.ActualOriginalQtCapFingerCurrentMatchedWindow.ambient_window_of_fresh_piping_arc),
    (detour, `Poincare4D.ActualOriginalRelativeLensGeometry.originalRelativeLensGeometryTarget_holds),
    (detour, transport),
    (transport, `Poincare4D.ActualNativePipingRelativeArcTransport.nativePipingRelativeArcTransportTarget_holds),
    (transport, complementary),
    (transport, `IsLocalDiffeomorphAt.isInteriorPoint_iff)]
  let mut required : Array Name := #[]
  for (_, supplier) in checkedReadPairs do
    unless required.contains supplier do required := required.push supplier
  for (user, supplier) in checkedReadPairs do
    let some (.thmInfo info) := env.find? user | throwError "Missing direct reader {user}"
    unless info.value.getUsedConstants.contains supplier do
      throwError "Missing direct supplier {supplier} of {user}"
    liftIO <| IO.println s!"DIRECT {user} {supplier}"
  let inheritedCoreRuntime : Array Name := #[
    `Lean.Name.anonymous, `Lean.Name.str, `Nat.repr, `List.attachWith, `Array.foldlM]
  let mut seen : Std.HashSet Name := {}
  for phase in [:2] do
    let mut stack := if phase == 0 then contracts.map (·.1)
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
        unless seen.contains dep do throwError "Missing actual original sphere/Qt window dependency {dep}"
        let some idx := env.getModuleIdxFor? dep | throwError "Missing actual provider {dep}"
        liftIO <| IO.println s!"PROVIDER {env.header.modules[idx.toNat]!.module} {dep}"
  liftIO <| IO.println s!"ALL {ownedNames.size} private {privateCount} generated {generatedCount} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {contracts.size} LITERALS {contracts.size} STD3 {allowed}"
