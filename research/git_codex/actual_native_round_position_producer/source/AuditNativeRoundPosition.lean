import NativeRoundPositionRaw
import PositionProbe
import Lean

set_option autoImplicit false
namespace Poincare4D.ActualNativeRoundPositionProducer
/-- Actual bounded milestone scope. -/
def reviewScope : String := "Original native round Position on JFour, same prepared Bnew and alpha, all actual endpoints and fixed regular exit; not a clearing step, embedded Whitney disk, DET, infinite Casson, handle cancellation or original theorem."
end Poincare4D.ActualNativeRoundPositionProducer

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let target := `Poincare4D.ActualNativeRoundPositionProducer.nativeRoundPreparedPositionTarget
    let proof := `Poincare4D.ActualNativeRoundPositionProducer.nativeRoundPreparedPositionTarget_holds
    let raw := `Poincare4D.ActualNativeRoundPositionProducer.actual_native_round_prepared_position
    let main ← getConstInfo proof
    let lit ← getConstInfo raw
    unless ← Meta.isDefEq main.type (← Meta.mkConstWithFreshMVarLevels target) do
      throwError "Main acquired additional hypotheses"
    unless ← Meta.isDefEq main.type lit.type do
      throwError "Literal raw consumer differs from frozen target"
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`NativeRoundPositionTarget, `NativeRoundPositionCore,
    `NativeRoundPositionMain, `NativeRoundPositionRaw, `PositionProbe, `AuditNativeRoundPosition]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  for (n, ci) in env.constants.toList do
    let mod := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditNativeRoundPosition
    if owned.contains mod then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration: {n}"
      counts := counts.insert mod (counts.getD mod 0 + 1)
      total := total + 1
      liftIO <| IO.println s!"AUDIT\t{mod}\t{n}\tprivate={isPrivateName n}\tgenerated={n.isInternalDetail}\t{axs}"
  for mod in owned do
    if counts.getD mod 0 == 0 && mod != `PositionProbe then throwError "Empty owned module: {mod}"
    liftIO <| IO.println s!"MODULE\t{mod}\t{counts.getD mod 0}"
  liftIO <| IO.println s!"ALL\t{total}"
  liftIO <| IO.println "NATIVE_ROUND_POSITION_EXACT_RAW_STD3_SAFETY_PASS"
  liftIO <| IO.println "POSITION_ON_JFOUR_NOT_CLEARING_OR_ORIGINAL_THEOREM"
