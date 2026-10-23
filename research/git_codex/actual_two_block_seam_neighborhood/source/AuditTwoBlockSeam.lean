import TwoBlockSeamRaw
import TwoBlockSeamRawType
import TwoBlockSeamConsumer
import Lean

set_option autoImplicit false

#print axioms Poincare4D.ActualTwoBlockSeamNeighborhood.seamMap_strict_openEmbedding
#print axioms Poincare4D.ActualTwoBlockSeamNeighborhood.actualTwoBlockSeamNeighborhoodTarget_holds
#print axioms Poincare4D.ActualTwoBlockSeamNeighborhood.actual_two_block_seam_neighborhood

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let main ← getConstInfo `Poincare4D.ActualTwoBlockSeamNeighborhood.actualTwoBlockSeamNeighborhoodTarget_holds
    let raw ← getConstInfo `Poincare4D.ActualTwoBlockSeamNeighborhood.actual_two_block_seam_neighborhood
    unless ← Meta.isDefEq main.type raw.type do
      throwError "Literal raw consumer mismatch"
    unless ← Meta.isDefEq main.type (← Meta.mkConstWithFreshMVarLevels
      `Poincare4D.ActualTwoBlockSeamNeighborhood.actualTwoBlockSeamNeighborhoodTarget) do
      throwError "Frozen target changed or extra premise inserted"
    unless ← Meta.isDefEq raw.type (← Meta.mkConstWithFreshMVarLevels
      `Poincare4D.ActualTwoBlockSeamNeighborhood.rawTwoBlockSeamNeighborhoodType) do
      throwError "Preproof raw type mismatch"
  let env := (← getEnv).setExporting false
  let required : Array Name := #[`TwoBlockSeamTarget, `TwoBlockSeamRawType,
    `TwoBlockSeamCore, `TwoBlockSeamOpen, `TwoBlockSeamMain, `TwoBlockSeamRaw, `TwoBlockSeamConsumer,
    `AuditTwoBlockSeam]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let mut privateCount := 0
  let mut generatedCount := 0
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditTwoBlockSeam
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
    if counts.getD m 0 == 0 && m != `AuditTwoBlockSeam then
      throwError "Empty owned mathematical module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{counts.getD m 0}"
  liftIO <| IO.println s!"ALL\t{total}\tPRIVATE\t{privateCount}\tGENERATED\t{generatedCount}"
  liftIO <| IO.println "ACTUAL_TWO_BLOCK_SEAM_NEIGHBORHOOD_STD3_SAFETY_EXACT_RAW_PASS"
