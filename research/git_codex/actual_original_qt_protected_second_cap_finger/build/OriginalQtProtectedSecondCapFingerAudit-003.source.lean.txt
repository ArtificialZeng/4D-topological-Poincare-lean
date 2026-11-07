import OriginalQtProtectedSecondCapFingerMain
import Lean

set_option autoImplicit false
set_option maxRecDepth 4096

open Lean in
private def countConstant (wanted : Name) (expr : Expr) : Nat := (visit expr {}).1
where
  visit (expr : Expr) (cache : ExprStructMap Nat) : Nat × ExprStructMap Nat :=
    if let some count := cache[ExprStructEq.mk expr]? then (count, cache) else
      let (count, cache) := match expr with
        | .const name _ => (if name == wanted then 1 else 0, cache)
        | .app f a | .lam _ f a _ | .forallE _ f a _ =>
          let (left, cache) := visit f cache
          let (right, cache) := visit a cache
          (left + right, cache)
        | .letE _ ty val body _ =>
          let (typeCount, cache) := visit ty cache
          let (valueCount, cache) := visit val cache
          let (bodyCount, cache) := visit body cache
          (typeCount + valueCount + bodyCount, cache)
        | .mdata _ body | .proj _ _ body => visit body cache
        | _ => (0, cache)
      (count, cache.insert (ExprStructEq.mk expr) count)
  termination_by structural expr

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[
    `OriginalQtProtectedSecondCapFingerTarget, `OriginalQtProtectedSecondCapFingerLiteral,
    `OriginalQtProtectedSecondCapFingerMatch, `OriginalQtProtectedSecondCapFingerMoveNative,
    `OriginalQtProtectedSecondCapFingerPreservation, `OriginalQtProtectedSecondCapFingerWitness,
    `OriginalQtProtectedSecondCapFingerCore, `OriginalQtProtectedSecondCapFingerMain]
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
      ownedNames := ownedNames.push name
      if isPrivateName name then privateCount := privateCount + 1
      if name.isInternalDetail then generatedCount := generatedCount + 1
      liftIO <| IO.println s!"AUDIT {modName} {name}"
  let contracts : Array (Name × Name × Name) := #[
    (`Poincare4D.ActualOriginalQtProtectedSecondCapFinger.originalQtProtectedSecondCapFingerTarget_holds,
      `Poincare4D.ActualOriginalQtProtectedSecondCapFinger.originalQtProtectedSecondCapFingerTarget,
      `Poincare4D.ActualOriginalQtProtectedSecondCapFinger.originalQtProtectedSecondCapFingerTarget_literal)]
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
    -- The checked `Iff.rfl` term certifies definitional equality of both sides.
    unless ci.value.getAppFn.isConstOf `Iff.rfl do
      throwError "Missing definitional literal proof {contract}"
    liftIO <| IO.println s!"SUPPLIED {proof} {raw} LITERAL {contract}"

  let consumers : Array Name := #[
    `Poincare4D.ActualOriginalQtProtectedSecondCapFinger.exact_raw_original_qt_protected_second_cap_finger]
  for i in [:contracts.size] do
    let (proof, _, literal) := contracts[i]!
    let consumer := consumers[i]!
    let some (.thmInfo mi) := env.find? consumer | throwError "Missing literal consumer {consumer}"
    let some (.thmInfo li) := env.find? literal | throwError "Missing full literal {literal}"
    let levelParams := mi.levelParams.map Level.param
    unless li.levelParams.length == mi.levelParams.length do
      throwError "Changed literal consumer levels {consumer}"
    let rhs := (li.type.instantiateLevelParams li.levelParams levelParams).getArg! 1
    if mi.type != rhs then
      unless (← liftTermElabM <| Meta.isDefEq mi.type rhs) do
        throwError "Changed literal consumer type {consumer}"
    let used := mi.value.getUsedConstants
    unless used.contains proof && used.contains literal do
      throwError "Literal consumer must consume the actual proof and full literal {consumer}"
    liftIO <| IO.println s!"EXACT_LITERAL_CONSUMER {consumer} {proof} {literal}"
  let ns := `Poincare4D.ActualOriginalQtProtectedSecondCapFinger
  let core := ns ++ `originalQtProtectedSecondCapFingerTarget_holds
  let parent := `Poincare4D.ActualOriginalQtCapFingerSphereQtWindow.originalQtCapFingerSphereQtWindowTarget_holds
  let matching := ns ++ `second_matched_window_of_supplied_A₂
  let move := ns ++ `actual_second_cap_finger_native
  let preserve := ns ++ `second_finger_preserves_first_pairs
  let combine := ns ++ `combine_second_finger_ledgers
  let witness := ns ++ `second_finger_same_F_witness
  let protection := ns ++ `second_finger_original_protected_reads
  let valueOf (name : Name) : Option Expr := do
    let info ← env.find? name
    info.value? (allowOpaque := true)
  let mut parentCount := 0
  for name in ownedNames do
    if let some value := valueOf name then
      if value.getUsedConstants.contains parent then
        parentCount := parentCount + countConstant parent value
  unless parentCount == 1 do
    throwError "Expected one invocation of the actual sphere/Qt parent, found {parentCount}"
  liftIO <| IO.println s!"ONE_PARENT_INVOCATION {parent} {parentCount}"
  let privateNames := ownedNames.filter fun name =>
    isPrivateName name && name.toString.endsWith ".native_coefficient_eq_of_same_source_germs"
  unless privateNames.size == 1 do throwError "Missing unique first coefficient germ comparison"
  let coeff := privateNames[0]!
  let checkedReadPairs : Array (Name × Name) := #[
    (core, parent), (core, matching), (core, move), (core, preserve), (core, combine),
    (core, witness), (core, protection),
    (matching, `Poincare4D.ActualNativePipingSelectedCapRooms.nativePipingSelectedCapRoomsTarget_holds),
    (matching, `Poincare4D.ActualNativePipingLensHalfPlaneStrip.nativePipingLensHalfPlaneStripTarget_holds),
    (matching, `Poincare4D.ActualNativeCapFingerSurvivorRoom.nativeCapFingerSurvivorRightTangentTarget_holds),
    (matching, `Poincare4D.ActualNativePipingCurrentCapExit.nativePipingCurrentCapExitTarget_holds),
    (matching, `Poincare4D.ActualOriginalQtCapFingerCurrentMatchedWindow.matched_window_of_current_endpoint_reads),
    (move, `Poincare4D.ActualNativePipingCompactCapClearance.nativePipingCompactCapClearanceTarget_holds),
    (move, `Poincare4D.ActualNativeWhitneyCapFingerDoubleLedger.doubleLedger_of_fingerRead),
    (move, `Poincare4D.ActualNativeWhitneyCapFingerSignedDoubles.signedDoubles_of_fingerRead),
    (move, `Poincare4D.ActualNativeWhitneyCapFingerSignedDoubles.nativeSelfTransverse_of_finger_ledger),
    (preserve, coeff),
    (coeff, `Poincare4D.ActualNativeChartMixedCoefficient.nativeChartPlaneCoefficient_eq_written),
    (witness, `Poincare4D.ActualOriginalProtectedFingerWitnessTransfer.originalProtectedFingerWitnessTransferTarget_holds)]
  let mut required : Array Name := #[]
  for (_, supplier) in checkedReadPairs do
    unless required.contains supplier do required := required.push supplier
  for (reader, supplier) in checkedReadPairs do
    let some value := valueOf reader | throwError "Missing direct reader {reader}"
    let mut remaining := value.getUsedConstants
    let mut seen : Std.HashSet Name := {}
    let mut found := false
    while !remaining.isEmpty && !found do
      let name := remaining.back!
      remaining := remaining.pop
      if name == supplier then
        found := true
      else if !seen.contains name && reader.isPrefixOf name && name != reader then
        seen := seen.insert name
        if let some aux := valueOf name then remaining := remaining ++ aux.getUsedConstants
    unless found do throwError "Missing direct supplier {supplier} of {reader}"
    liftIO <| IO.println s!"DIRECT {reader} {supplier}"
  let inheritedCoreRuntime : Array Name := #[
    `Lean.Name.anonymous, `Lean.Name.str, `Nat.repr, `List.attachWith, `Array.foldlM]
  let mut seen : Std.HashSet Name := {}
  let mut closureAxioms : Array Name := #[]
  -- A shared traversal from every owned declaration checks each axiom dependency once.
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
        if info.isAxiom then
          unless allowed.contains name do throwError "Nonstandard closure axiom {name}"
          closureAxioms := closureAxioms.push name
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
        unless seen.contains dep do throwError "Missing actual original second cap finger dependency {dep}"
        let some idx := env.getModuleIdxFor? dep | throwError "Missing actual provider {dep}"
        liftIO <| IO.println s!"PROVIDER {env.header.modules[idx.toNat]!.module} {dep}"
  unless allowed.all closureAxioms.contains do throwError "Expected standard axioms in closure {closureAxioms}"
  liftIO <| IO.println s!"ALL {ownedNames.size} private {privateCount} generated {generatedCount} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {contracts.size} LITERALS {contracts.size} STD3 {allowed}"
