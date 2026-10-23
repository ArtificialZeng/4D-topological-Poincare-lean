import SourceDomainStationaryRaw
import SourceLocalStationaryTarget
import Lean
set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    for (targetName, mainName, rawName) in #[
      (`Poincare4D.ActualSourceLocalStationaryDiffeomorph.sourceDomainStationaryDiffeomorphTarget,
       `Poincare4D.ActualSourceLocalStationaryDiffeomorph.sourceDomainStationaryDiffeomorphTarget_holds,
       `Poincare4D.ActualSourceLocalStationaryDiffeomorph.actual_source_local_stationary_boundary_chart)] do
      let main ← getConstInfo mainName
      let raw ← getConstInfo rawName
      unless ← Meta.isDefEq main.type (← Meta.mkConstWithFreshMVarLevels targetName) do
        throwError "Main has extra hypotheses: {mainName}"
      unless ← Meta.isDefEq main.type raw.type do
        throwError "Literal raw target differs: {rawName}"
  let env := (← getEnv).setExporting false
  let required : Array Name := #[`SourceLocalStationaryTarget, `SourceDomainStationaryTarget, `SourceLocalStationaryDifferential, `SourceDomainStationaryCore, `SourceDomainStationaryRaw]
  let owned := required ++ #[`AuditSourceDomainStationary]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let mut privateCount := 0
  let mut generatedCount := 0
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditSourceDomainStationary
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
  liftIO <| IO.println "ACTUAL_SOURCE_LOCAL_STATIONARY_DIFFEOMORPH_EXACT_RAW_STD3_SAFETY_PASS"
  liftIO <| IO.println "ACTUAL_OPEN_DOMAINS_SAME_STATIONARY_MAP_FULL_COMPACT_AXIS_UNIFORM_ROOM"
