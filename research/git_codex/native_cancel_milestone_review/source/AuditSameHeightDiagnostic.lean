import SameHeightDiagnostic
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count := 0
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => env.mainModule
    if m == `SameHeightDiagnostic || m == env.mainModule then
      let axs ← collectAxioms n
      unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains) do
        throwError "Nonstandard axiom: {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration: {n}"
      count := count+1
      liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless count > 0 do throwError "Empty diagnostic"
  liftIO <| IO.println s!"SAME_HEIGHT_DIAGNOSTIC_OWNED_STD3_SAFETY_PASS COUNT={count}"

#print axioms Poincare4D.NativeCancelMilestoneReview.same_height_original_data_and_prescribed_product
