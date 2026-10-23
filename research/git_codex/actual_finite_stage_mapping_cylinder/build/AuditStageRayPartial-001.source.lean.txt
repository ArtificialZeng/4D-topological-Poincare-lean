import StageRayNegative
import Lean

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let required : Array Name := #[`StageRayPieces, `StageRayPasting, `StageRayOverlap,
    `StageRaySpine, `StageRaySeam, `StageRayCover, `StageRayNegative, `AuditStageRayPartial]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let mut privateCount := 0
  let mut generatedCount := 0
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditStageRayPartial
    if required.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration: {n}"
      counts := counts.insert m (counts.getD m 0 + 1)
      total := total + 1
      if isPrivateName n then privateCount := privateCount + 1
      if n.isInternalDetail then generatedCount := generatedCount + 1
      liftIO <| IO.println s!"AUDIT\t{m}\t{n}\tprivate={isPrivateName n}\tgenerated={n.isInternalDetail}\t{axs}"
  for m in required do
    if counts.getD m 0 == 0 && m != `AuditStageRayPartial then
      throwError "Empty owned mathematical module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{counts.getD m 0}"
  liftIO <| IO.println s!"ALL\t{total}\tPRIVATE\t{privateCount}\tGENERATED\t{generatedCount}"
  liftIO <| IO.println "ORIGINAL_STAGE_RAY_PARTIAL_STD3_SAFETY_PASS; POSITIVE_INJECTION_AND_AWAY_OPEN"

#print axioms Poincare4D.ActualFiniteStageRays.actualRay_cover
#print axioms Poincare4D.ActualFiniteStageRays.actualRay_negative_range
