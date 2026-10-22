import RoundExitGermRaw
import Lean

set_option autoImplicit false
namespace Poincare4D.ActualRoundExitGerm
/-- Exact source boundary identity only; no ExitData/clearing completion claim. -/
def reviewScope : String := "q=-I exact original round lower-edge germ and its actual composition; not full ExitData, clearing, embedded disk or the original theorem."
end Poincare4D.ActualRoundExitGerm

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    for (target, proof, raw) in #[
      (`Poincare4D.ActualRoundExitGerm.roundExitSourceTarget,
       `Poincare4D.ActualRoundExitGerm.roundExitSourceTarget_holds,
       `Poincare4D.ActualRoundExitGerm.actual_round_exit_source),
      (`Poincare4D.ActualRoundExitGerm.roundExitCompositionTarget,
       `Poincare4D.ActualRoundExitGerm.roundExitCompositionTarget_holds,
       `Poincare4D.ActualRoundExitGerm.actual_round_exit_composition)] do
      let main ← getConstInfo proof
      let lit ← getConstInfo raw
      unless ← Meta.isDefEq main.type (← Meta.mkConstWithFreshMVarLevels target) do
        throwError "Main acquired extra hypotheses: {proof}"
      unless ← Meta.isDefEq main.type lit.type do
        throwError "Literal raw target differs: {raw}"
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`RoundExitGermTarget, `RoundExitGermCore,
    `RoundExitGermMain, `RoundExitGermRaw, `AuditRoundExitGerm]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  for (n, ci) in env.constants.toList do
    let mod := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditRoundExitGerm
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
  liftIO <| IO.println "ROUND_EXIT_EXACT_RAW_STD3_SAFETY_PASS"
  liftIO <| IO.println "SOURCE_GERM_ONLY_NOT_FULL_EXITDATA_CLEARING"
