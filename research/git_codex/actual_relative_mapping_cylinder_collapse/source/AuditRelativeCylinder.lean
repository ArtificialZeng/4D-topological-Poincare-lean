import RelativeCylinderRaw
import Lean
set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let pairs : Array (Name × Name × Name) := #[
    (`Poincare4D.RelativeMappingCylinderCollapse.relativeCylinderTarget,
     `Poincare4D.RelativeMappingCylinderCollapse.relativeCylinderTarget_holds,
     `Poincare4D.RelativeMappingCylinderCollapse.exactCylinderRaw),
    (`Poincare4D.RelativeMappingCylinderCollapse.relativeMappingCylinderTarget,
     `Poincare4D.RelativeMappingCylinderCollapse.relativeMappingCylinderTarget_holds,
     `Poincare4D.RelativeMappingCylinderCollapse.exactMappingCylinderRaw)]
  for (targetName, mainName, rawName) in pairs do
    liftTermElabM do
      let main ← getConstInfo mainName
      let raw ← getConstInfo rawName
      unless ← Meta.isDefEq main.type (← Meta.mkConstWithFreshMVarLevels targetName) do
        throwError "Extra hypotheses: {mainName}"
      unless ← Meta.isDefEq main.type raw.type do
        throwError "Raw type mismatch: {rawName}"
    liftIO <| IO.println s!"EXACT_RAW_DEF_EQ\t{targetName}\t{mainName}\t{rawName}"
  let env := (← getEnv).setExporting false
  let required : Array Name := #[`RelativeCylinderTarget, `RelativeCylinderRawType,
    `RelativeCylinderScalar, `RelativeCylinderContinuity, `RelativeCylinderQuotient,
    `RelativeCylinderRetract, `RelativeCylinderRaw]
  let owned := required ++ #[`AuditRelativeCylinder]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let mut privateCount := 0
  let mut generatedCount := 0
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditRelativeCylinder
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
  liftIO <| IO.println "RELATIVE_MAPPING_CYLINDER_EXACT_RAW_STD3_SAFETY_PASS"
  liftIO <| IO.println "AUTHOR_MECHANICAL_GATE_NOT_INDEPENDENT_SEMANTIC_REVIEW"


#print axioms Poincare4D.RelativeMappingCylinderCollapse.relativeMappingCylinderTarget_holds
#print axioms Poincare4D.RelativeMappingCylinderCollapse.relativeSDR
