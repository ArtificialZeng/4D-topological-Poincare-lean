import Fixed
import OneStep
import TwoStep
import Nonvacuity
import TwoTarget
import Refined
import FiniteN
import FiniteNNonvac
import LocallyFiniteComposition
import CountableAssembly
import Monotone
import Pipeline
import CountablePipeline
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`Fixed,`OneStep,`TwoStep,`Nonvacuity,`TwoTarget,`Refined,`FiniteN,`FiniteNNonvac,`LocallyFiniteComposition,`CountableAssembly,`Monotone,`Pipeline,`CountablePipeline]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Bad axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{owner}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
