import ReembeddingCoreRaw
import Lean
set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let raw ← getConstInfo `Poincare4D.ActualReembeddingContract.rawActualBlockMappingCylinder
    match raw.type with
    | .forallE _ domain _ _ =>
      unless ← Meta.isDefEq domain (mkConst
        `Poincare4D.ActualReembeddingContract.actualBlockMappingCylinderTarget) do
        throwError "The unproved target must remain an explicit first premise"
    | _ => throwError "Missing explicit conditional consumer premise"
  let env := (← getEnv).setExporting false
  let required : Array Name := #[`ReembeddingCoreTarget, `ReembeddingCoreConsistency, `ReembeddingCoreRaw]
  let owned := required ++ #[`AuditReembeddingCoreContract]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let mut privateCount := 0
  let mut generatedCount := 0
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditReembeddingCoreContract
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
  liftIO <| IO.println "REEMBEDDING_CONTRACT_STD3_SAFETY_PASS"
  liftIO <| IO.println "EXISTENCE_TARGET_UNPROVED_AND_EXPLICIT_IN_RAW_CONSUMER"

#print axioms Poincare4D.ActualReembeddingContract.negativeFace_subset_boundary
#print axioms Poincare4D.ActualReembeddingContract.positiveBoundary_subset_boundary
#print axioms Poincare4D.ActualReembeddingContract.coreBoundary_subset_core
#print axioms Poincare4D.ActualReembeddingContract.rawActualBlockMappingCylinder
