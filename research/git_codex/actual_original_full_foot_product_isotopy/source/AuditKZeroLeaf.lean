import KZeroJetCore
import Lean

namespace Poincare4D.ActualFootProductIsotopyLeafGate
theorem gate_k_zero : Poincare4D.ActualFootProductIsotopy.kZeroJetTarget :=
  Poincare4D.ActualFootProductIsotopy.kZeroJetTarget_holds
end Poincare4D.ActualFootProductIsotopyLeafGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`FootIsotopyTarget,`KZeroJetCore,`AuditKZeroLeaf]
  let mut count := 0
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditKZeroLeaf
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted declaration {n}"
      count := count+1
  let p := `Poincare4D.ActualFootProductIsotopy.kZeroJetTarget_holds
  let t := `Poincare4D.ActualFootProductIsotopy.kZeroJetTarget
  let some ci := env.find? p | throwError "Missing actual K zero jet producer"
  unless ci.type == mkConst t do throwError "Raw zero-jet type changed"
  liftIO <| IO.println s!"HISTORICAL_LEAF_ONLY ALL{count} STD3 EXACT_RAW1 NO_FULL_CONSUMER_CHECK_IN_THIS_GATE"
