import ParameterBaseChange
import ClosedCoverLocalHomeomorph
import RegularFamilyTimePasting
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 liftIO do
  for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"

open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`ParameterBaseChange, `ClosedCoverLocalHomeomorph, `RegularFamilyTimePasting]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    let impl := (Lean.Compiler.getImplementedBy? env n).isSome
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || impl then throwError "Rejected {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Bad axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{owner}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
