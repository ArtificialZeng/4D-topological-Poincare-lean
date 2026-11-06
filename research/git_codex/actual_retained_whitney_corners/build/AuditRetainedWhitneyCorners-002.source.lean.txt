import RetainedSignedCornerPairCore
import Lean

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[
    `NativeMixedFromCoefficientTarget, `NativeMixedFromCoefficientLiteral, `NativeMixedFromCoefficientCore,
    `NativeCornerVelocitiesTarget, `NativeCornerVelocitiesLiteral, `NativeCornerVelocitiesCore,
    `RetainedCornerPairTarget, `RetainedCornerPairLiteral, `RetainedCornerPairCore,
    `RetainedSignedCornerPairTarget, `RetainedSignedCornerPairLiteral, `RetainedSignedCornerPairCore]
  let mut covered : Std.HashSet Name := {}
  let mut count := 0
  let mut privateCount := 0
  let mut generatedCount := 0
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let modName := env.header.moduleNames[idx.toNat]!
      if owned.contains modName then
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
    (`Poincare4D.ActualRetainedWhitneyCorners.actual_native_mixed_from_coefficient,
      `Poincare4D.ActualRetainedWhitneyCorners.nativeMixedFromCoefficientTarget,
      `Poincare4D.ActualRetainedWhitneyCorners.nativeMixedFromCoefficient_exact),
    (`Poincare4D.ActualRetainedWhitneyCorners.actual_native_corner_velocities,
      `Poincare4D.ActualRetainedWhitneyCorners.nativeCornerVelocitiesTarget,
      `Poincare4D.ActualRetainedWhitneyCorners.nativeCornerVelocities_exact),
    (`Poincare4D.ActualRetainedWhitneyCorners.actual_retained_corners_from_mixed,
      `Poincare4D.ActualRetainedWhitneyCorners.retainedCornerFromMixedTarget,
      `Poincare4D.ActualRetainedWhitneyCorners.retainedCornerFromMixed_exact),
    (`Poincare4D.ActualRetainedWhitneyCorners.actual_retained_corners_forget,
      `Poincare4D.ActualRetainedWhitneyCorners.retainedCornerForgetTarget,
      `Poincare4D.ActualRetainedWhitneyCorners.retainedCornerForget_exact),
    (`Poincare4D.ActualRetainedWhitneyCorners.actual_retained_signed_corner_pair,
      `Poincare4D.ActualRetainedWhitneyCorners.retainedSignedCornerPairTarget,
      `Poincare4D.ActualRetainedWhitneyCorners.retainedSignedCornerPair_exact)]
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

  let main := `Poincare4D.ActualRetainedWhitneyCorners.actual_retained_signed_corner_pair
  let required : Array Name := #[
    `Poincare4D.ActualRetainedWhitneyCorners.actual_retained_corners_from_mixed,
    `Poincare4D.ActualRetainedWhitneyCorners.actual_native_mixed_from_coefficient,
    `Poincare4D.ActualRetainedWhitneyCorners.actual_native_corner_velocities,
    `Poincare4D.ActualOriginalMatchedWhitneyCircle.matchedCircleForPairProperty,
    `Poincare4D.ActualNativeSpherePositiveFrame.actual_sphere_positive_frame_exists,
    `Poincare4D.ActualFixedSheetTransverseStep.native_mixed_complementary,
    `Poincare4D.ActualSmoothMorseNormalProducts.cellBoundary3_factor_smooth,
    `Poincare4D.ActualLocalPairTransversality.tangentTransport_apply_native,
    `Matrix.mulVec_surjective_iff_isUnit]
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
        unless seen.contains dep do throwError "Missing actual signed corner dependency {dep}"
        let some idx := env.getModuleIdxFor? dep | throwError "Missing actual provider {dep}"
        liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[idx.toNat]!} {dep}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generatedCount} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {contracts.size} LITERALS {contracts.size} STD3 {allowed}"
