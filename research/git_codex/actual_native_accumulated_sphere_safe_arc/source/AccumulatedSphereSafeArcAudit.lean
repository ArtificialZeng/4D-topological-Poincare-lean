import AccumulatedSphereSafeArcMain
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
    `AccumulatedSphereSafeArcTarget, `AccumulatedSphereSafeArcLiteral,
    `AccumulatedSphereSafeArcCore, `AccumulatedSphereSafeArcMain]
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
  let main := `Poincare4D.ActualNativeAccumulatedSphereSafeArc.nativeAccumulatedSphereSafeArcTarget_holds
  let raw := `Poincare4D.ActualNativeAccumulatedSphereSafeArc.nativeAccumulatedSphereSafeArcTarget
  let lit := `Poincare4D.ActualNativeAccumulatedSphereSafeArc.nativeAccumulatedSphereSafeArcFullLiteralTarget
  let contract := `Poincare4D.ActualNativeAccumulatedSphereSafeArc.nativeAccumulatedSphereSafeArc_full_literal_iff
  let litProof := `Poincare4D.ActualNativeAccumulatedSphereSafeArc.exact_raw_native_accumulated_sphere_safe_arc
  let some (.thmInfo pi) := env.find? main | throwError "Missing exact raw supplier"
  let some (.defnInfo ri) := env.find? raw | throwError "Missing frozen raw target"
  let some (.defnInfo li) := env.find? lit | throwError "Missing complete literal target"
  let some (.thmInfo ci) := env.find? contract | throwError "Missing literal equivalence"
  let some (.thmInfo lpi) := env.find? litProof | throwError "Missing literal supplier"
  let levels := pi.levelParams.map Level.param
  unless pi.levelParams.length == ri.levelParams.length &&
      pi.levelParams.length == li.levelParams.length &&
      pi.levelParams.length == ci.levelParams.length &&
      pi.levelParams.length == lpi.levelParams.length &&
      pi.type == mkConst raw levels do
    throwError "Changed raw supplier type"
  let ct := ci.type.instantiateLevelParams ci.levelParams levels
  let lpt := lpi.type.instantiateLevelParams lpi.levelParams levels
  unless ct.isAppOfArity `Iff 2 && ct.getArg! 0 == mkConst raw levels &&
      ct.getArg! 1 == mkConst lit levels do
    throwError "Changed literal equivalence or supplier"
  let rb := ri.value.instantiateLevelParams ri.levelParams levels
  let lb := li.value.instantiateLevelParams li.levelParams levels
  unless rb.isForall && lb.isForall && lpt.isForall &&
      (← liftTermElabM <| Meta.isDefEq rb lb) &&
      (← liftTermElabM <| Meta.isDefEq lpt lb) do
    throwError "Literal and expanded consumer do not match the frozen raw target"
  let consumerDependencies := lpi.value.getUsedConstants
  unless consumerDependencies.contains main && consumerDependencies.contains contract do
    throwError "Expanded consumer does not use the raw supplier and its literal equivalence"
  liftIO <| IO.println s!"SUPPLIED {main} {raw}"
  liftIO <| IO.println s!"SUPPLIED {litProof} {lit} LITERAL {contract}"

  let direct : Array Name := #[
    `Poincare4D.ActualNativeWhitneyPipingCellAvoidance.nativeWhitneyPipingArcFiniteAvoidanceTarget_holds,
    `Poincare4D.ActualNativeCapFingerSurvivorRoom.nativeCapFingerSurvivorRightTangentTarget_holds,
    `Poincare4D.ActualOriginalQtProtectedCapFinger.complementary_of_cap_hit_germ]
  let proofDependencies := pi.value.getUsedConstants
  for dep in direct do
    unless proofDependencies.contains dep do throwError "Missing actual direct arc supplier {dep}"
    liftIO <| IO.println s!"DIRECT {dep}"
  let actualArc := direct[0]!
  let mut arcCount := 0
  for name in ownedNames do
    let some info := env.find? name | throwError "Missing owned constant {name}"
    if let some value := info.value? (allowOpaque := true) then
      if value.getUsedConstants.contains actualArc then
        arcCount := arcCount + countConstant actualArc value
  unless arcCount == 1 do throwError "Expected one actual finite arc selection, found {arcCount}"
  liftIO <| IO.println s!"ONE_ACTUAL_ARC_INVOCATION {actualArc} {arcCount}"
  let required := direct ++ #[`Poincare4D.ActualOriginalDiskIsolation.compact_complexLens]
  let inheritedCoreRuntime : Array Name := #[
    `Lean.Name.anonymous, `Lean.Name.str, `Nat.repr, `List.attachWith, `Array.foldlM]
  let mut seen : Std.HashSet Name := {}
  let mut closureAxioms : Array Name := #[]
  for phase in [:2] do
    let mut stack := if phase == 0 then #[main]
      else #[main,raw,lit,contract,litProof] ++ ownedNames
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
        unless seen.contains dep do throwError "Missing actual current-cap exit dependency {dep}"
        let some idx := env.getModuleIdxFor? dep | throwError "Missing actual provider {dep}"
        liftIO <| IO.println s!"PROVIDER {env.header.modules[idx.toNat]!.module} {dep}"
  unless allowed.all closureAxioms.contains do throwError "Expected actual standard axioms {closureAxioms}"
  liftIO <| IO.println s!"ALL {ownedNames.size} private {privateCount} generated {generatedCount} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 2 LITERALS 1 STD3 {allowed}"
