import OriginalReferenceBaseProducer
import Lean

set_option autoImplicit false
namespace Poincare4D.ActualReferenceRelativeAdjunction
def reviewScope : String := "Actual original-W base square proved; reference face union target open."
end Poincare4D.ActualReferenceRelativeAdjunction

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let main ← getConstInfo `Poincare4D.ActualReferenceRelativeAdjunction.originalBaseAdjunctionTarget_holds
    let raw ← getConstInfo `Poincare4D.ActualReferenceRelativeAdjunction.exact_original_base_adjunction_raw
    unless main.type == mkConst `Poincare4D.ActualReferenceRelativeAdjunction.originalBaseAdjunctionTarget do
      throwError "Main is not the frozen original target"
    unless ← Meta.isDefEq main.type raw.type do throwError "Expanded raw type differs"
  let env := (← getEnv).setExporting false
  if env.contains `Poincare4D.ActualReferenceRelativeAdjunction.originalReferenceFaceUnionTarget_holds then
    throwError "The next open leaf has unexpectedly been represented as proved"
  let owned : Array Name := #[`ActualReferenceBaseAdjunction, `OriginalReferenceAdjunctionTarget,
    `OriginalReferenceBaseProducer, `AuditReferenceBaseAdjunction]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditReferenceBaseAdjunction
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
  liftIO <| IO.println s!"ALL\t{total}"
  liftIO <| IO.println "ORIGINAL_BASE_RAW_TYPE_STD3_SAFETY_PASS"
  liftIO <| IO.println "ORIGINAL_REFERENCE_FACE_UNION_TARGET_OPEN_NOT_PROVED"
