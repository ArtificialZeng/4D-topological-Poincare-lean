import ZeroPrescribedConsumer
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ZeroPrescribedTarget, `ZeroMatchedCore, `ZeroFrequencyChoice,
    `ZeroPrescribedMain, `ZeroPrescribedConsumer]
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  let mut privateCount := 0
  let mut internalCount := 0
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => env.mainModule
    if owned.contains m || m == env.mainModule then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Owned axiom/unsafe/partial/implementedBy: {n}"
      count := count + 1
      if isPrivateName n then privateCount := privateCount + 1
      if n.isInternalDetail then internalCount := internalCount + 1
      counts := counts.insert m (counts.getD m 0 + 1)
      liftIO <| IO.println s!"AUDIT\t{m}\t{n}\tprivate={isPrivateName n}\tinternal={n.isInternalDetail}\t{axs}"
  for m in owned do
    if counts.getD m 0 == 0 then throwError "No owned declarations: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{counts.getD m 0}"
  if counts.getD env.mainModule 0 != 0 then throwError "Gate introduced declarations"
  liftTermElabM do
    let main ← getConstInfo `Poincare4D.ActualOriginalZeroPrescribedFraming.originalZeroPrescribedFramingTarget_holds
    unless main.type == mkConst `Poincare4D.ActualOriginalZeroPrescribedFraming.originalZeroPrescribedFramingTarget do
      throwError "Main raw target changed"
    let raw ← getConstInfo `Poincare4D.ActualOriginalZeroPrescribedFraming.exact_raw_consumer
    unless raw.type == main.type do throwError "Raw target mismatch"
    let expanded ← getConstInfo `Poincare4D.ActualOriginalZeroPrescribedFraming.original_zero_prescribed_expanded_consumer
    unless ← Meta.isDefEq main.type expanded.type do throwError "Expanded native telescope mismatch"
  let suppliers : Array (Name × Name) := #[
    (`Poincare4D.ActualIntegerUniformFitting.originalUniformInsertionTarget_holds,`UniformInsertionCore),
    (`Poincare4D.ActualIntegerPrescribedSection.integerPrescribedSectionTarget_holds,`IntegerPrescribedMain),
    (`Poincare4D.ActualGeneralRelativeMatching.generalRelativeMatchingTarget_holds,`GeneralRelativeMatchingMain),
    (`Poincare4D.ActualIntegerCommonOrientation.integerCommonOrientationTarget_holds,`IntegerCommonOrientationCore),
    (`Poincare4D.ActualIntegerOriginalEuler.integerOriginalEulerTarget_holds,`IntegerEulerMain),
    (`Poincare4D.ActualIntegerFramingObstruction.actual_extension_iff_integer_zero,`ActualIntegerFraming),
    (`Poincare4D.ActualWholeBoundaryInteger.circleFrontier_surjective,`WholeBoundaryParameter)]
  for (n,m) in suppliers do
    let some idx := env.getModuleIdxFor? n | throwError "Supplier missing: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Wrong supplier module: {n}"
    liftIO <| IO.println s!"SUPPLIER\t{n}\t{m}"
  liftIO <| IO.println s!"COUNT\t{count}\tPRIVATE\t{privateCount}\tINTERNAL\t{internalCount}"
  liftIO <| IO.println "EXACT_RAW_EXPANDED_CONSUMER_AND_SUPPLIER_ORIGINS_PASS"
  liftIO <| IO.println "UNIQUE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
