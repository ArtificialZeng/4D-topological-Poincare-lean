import SingleDiskClearingRaw
import Lean

set_option autoImplicit false
namespace Poincare4D.ActualSingleDiskRegularClearing
/-- Precisely the actual conditional consumer that this scope proves. -/
def reviewScope : String := "Single-disk regular clearing in a genuinely boundaryless four-dimensional ambient manifold, using Unit; no embedding, DET, original JFour boundarylessness, or full original theorem claim."
end Poincare4D.ActualSingleDiskRegularClearing

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let target := `Poincare4D.ActualSingleDiskRegularClearing.singleDiskRegularClearingTarget
    let proof := `Poincare4D.ActualSingleDiskRegularClearing.singleDiskRegularClearingTarget_holds
    let raw := `Poincare4D.ActualSingleDiskRegularClearing.actual_single_disk_regular_clearing
    let main ← getConstInfo proof
    let lit ← getConstInfo raw
    unless ← Meta.isDefEq main.type (← Meta.mkConstWithFreshMVarLevels target) do
      throwError "Main acquired extra hypotheses"
    unless ← Meta.isDefEq main.type lit.type do
      throwError "Literal raw consumer differs from frozen target"
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`SingleDiskClearingTarget, `SingleDiskClearingCore,
    `SingleDiskClearingMain, `SingleDiskClearingRaw, `AuditSingleDiskClearing]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  for (n, ci) in env.constants.toList do
    let mod := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditSingleDiskClearing
    if owned.contains mod then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration: {n}"
      counts := counts.insert mod (counts.getD mod 0 + 1)
      total := total + 1
      liftIO <| IO.println s!"AUDIT\t{mod}\t{n}\tprivate={isPrivateName n}\tgenerated={n.isInternalDetail}\t{axs}"
  for mod in owned do
    if counts.getD mod 0 == 0 then throwError "Empty owned module: {mod}"
    liftIO <| IO.println s!"MODULE\t{mod}\t{counts.getD mod 0}"
  liftIO <| IO.println s!"ALL\t{total}"
  liftIO <| IO.println "SINGLE_DISK_CLEARING_EXACT_RAW_STD3_SAFETY_PASS"
  liftIO <| IO.println "GENUINE_BOUNDARYLESS_AMBIENT_NOT_EMBEDDING_OR_DET"
