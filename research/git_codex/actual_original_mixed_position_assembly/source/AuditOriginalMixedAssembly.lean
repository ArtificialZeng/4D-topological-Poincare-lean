import OriginalMixedPositionRaw
import Lean

set_option autoImplicit false
namespace Poincare4D.ActualOriginalMixedPositionAssembly
def reviewScope : String := "Exact original SAME-W collar/F/N relative mixed position, including unique disk preimages and both original side parameters; not embedded disk/dual/Whitney move/DET."
end Poincare4D.ActualOriginalMixedPositionAssembly

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let main ← getConstInfo `Poincare4D.ActualOriginalMixedPositionAssembly.originalRelativeMixedPositionTarget_holds
    let raw ← getConstInfo `Poincare4D.ActualOriginalMixedPositionAssembly.actual_original_relative_mixed_position
    let cond ← getConstInfo `Poincare4D.ActualOriginalMixedPositionAssembly.originalRelativeMixedPositionTarget_of_producers
    unless main.type == mkConst `Poincare4D.ActualNativeDualClearingNext.originalRelativeMixedPositionTarget do
      throwError "Main is not the unchanged original target, or has extra parameters"
    unless ← Meta.isDefEq main.type raw.type do throwError "Literal original raw type differs"
    let remaining ← mkArrow
      (mkConst `Poincare4D.ActualProtectedMixedTripleExclusion.protectedMixedTripleExclusionTarget)
      (mkConst `Poincare4D.ActualNativeDualClearingNext.originalRelativeMixedPositionTarget)
    let expected ← mkArrow
      (mkConst `Poincare4D.ActualFixedSheetProtectedPreparation.fixedSheetProtectedPreparationTarget)
      remaining
    unless ← Meta.isDefEq cond.type expected do throwError "Conditional assembly gained an extra premise"
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`AssemblyGeometry, `OriginalMixedAssembly,
    `OriginalMixedPositionMain, `OriginalMixedPositionRaw, `AuditOriginalMixedAssembly]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditOriginalMixedAssembly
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
  liftIO <| IO.println "ORIGINAL_RAW_TYPE_NO_EXTRA_PREMISES_STD3_SAFETY_PASS"
  liftIO <| IO.println "FINITE_MIXED_POSITION_ONLY_NOT_EMBEDDED_DUAL_DET"
