import OriginalSignedCoordinatesRaw
import Lean
set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let main ← getConstInfo `Poincare4D.ActualOriginalSignedCornerCoordinates.originalSignedCornerCoordinateTarget_holds
    let raw ← getConstInfo `Poincare4D.ActualOriginalSignedCornerCoordinates.actual_original_signed_corner_coordinates
    unless ← Meta.isDefEq main.type raw.type do
      throwError "Literal raw consumer mismatch"
    unless ← Meta.isDefEq main.type (← Meta.mkConstWithFreshMVarLevels
      `Poincare4D.ActualOriginalCornerCompatibilityNext.originalSignedCornerCoordinateTarget) do
      throwError "Frozen target changed or extra premise inserted"
  let env := (← getEnv).setExporting false
  let required : Array Name := #[`OriginalAmbientFrameFactor, `OriginalAmbientFrameOrientation, `OriginalCanonicalSheetMatrix, `OriginalComplexJointAlgebra, `OriginalComplexSourceOrientation, `OriginalCoordinateDerivativeTransport, `OriginalCoordinateFactorsMain, `OriginalEndpointCoordinateFactor, `OriginalEndpointSignAlgebra, `OriginalJointCoordinateFactor, `OriginalSignedCoordinatesMain, `OriginalSignedCoordinatesRaw, `OriginalSourceDerivativeTransport, `OriginalSourceOrientation]
  let owned := required ++ #[`OriginalSignedCoordinatesTarget, `AuditOriginalSignedCoordinates]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let mut privateCount := 0
  let mut generatedCount := 0
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditOriginalSignedCoordinates
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration: {n}"
      counts := counts.insert m (counts.getD m 0 + 1)
      total := total + 1
      if isPrivateName n then privateCount := privateCount + 1
      if n.isInternalDetail then generatedCount := generatedCount + 1
      liftIO <| IO.println s!"AUDIT\t{m}\t{n}\tprivate={isPrivateName n}\tgenerated={n.isInternalDetail}\t{axs}"
  for name in required do
    if counts.getD name 0 == 0 then throwError "Empty owned module: {name}"
    liftIO <| IO.println s!"MODULE\t{name}\t{counts.getD name 0}"
  liftIO <| IO.println s!"ALL\t{total}\tPRIVATE\t{privateCount}\tGENERATED\t{generatedCount}"
  liftIO <| IO.println "ACTUAL_ORIGINAL_SIGNED_CORNER_COORDINATES_STD3_SAFETY_PASS"
  liftIO <| IO.println "NATIVE_OPPOSITE_INPUT_RETAINED_FIXED_CHART_ORIENTATIONS_DERIVED"
