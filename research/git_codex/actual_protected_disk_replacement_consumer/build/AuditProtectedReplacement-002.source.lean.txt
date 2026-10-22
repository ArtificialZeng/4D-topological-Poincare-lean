import ProtectedMixedRegion
import Lean

set_option autoImplicit false
namespace Poincare4D.ActualProtectedDiskReplacement
def reviewScope : String := "Actual boundary-clean stability, compact collar/region, and SAME-beta protected-disk intermediate consumer; mixed triples remain open."
end Poincare4D.ActualProtectedDiskReplacement

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`BoundaryCleanStability, `ProtectedCollarShrink,
    `ProtectedReplacementConsumer, `ProtectedMixedRegion, `AuditProtectedReplacement]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditProtectedReplacement
    if owned.contains moduleName then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration: {n}"
      counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
      total := total + 1
      liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\tprivate={isPrivateName n}\tgenerated={n.isInternalDetail}\t{axs}"
  for name in owned do
    if counts.getD name 0 == 0 then throwError "Empty owned module: {name}"
    liftIO <| IO.println s!"MODULE\t{name}\t{counts.getD name 0}"
  let targets : Array Name := #[
    `Poincare4D.ActualProtectedDiskReplacement.boundary_clean_common_ball,
    `Poincare4D.ActualProtectedDiskReplacement.shrink_protected_collar,
    `Poincare4D.ActualProtectedDiskReplacement.protected_disk_of_actual_replacement,
    `Poincare4D.ActualProtectedDiskReplacement.prepare_original_mixed_region]
  for n in targets do
    let ty ← liftTermElabM do
      let ci ← getConstInfo n
      unless ci.isTheorem do throwError "Missing proved theorem: {n}"
      let ty ← Meta.ppExpr ci.type
      pure (toString ty)
    liftIO <| IO.println s!"PROVED_RAW_TYPE\t{n}\n{ty}\nEND_PROVED_RAW_TYPE"
  liftIO <| IO.println s!"ALL\t{total}"
  liftIO <| IO.println "OWNED_CURRENT_PRIVATE_GENERATED_STD3_SAFETY_PASS"
  liftIO <| IO.println "INTERMEDIATE_CONSUMER_ONLY_MIXED_TRIPLE_PRODUCER_OPEN"
