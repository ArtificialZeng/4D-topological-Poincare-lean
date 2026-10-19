import OriginalCubicalTwoHandleRestoration
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let owners : Array Name := #[`TwoHandleGermTransport, `OriginalCubicalTwoHandleRestoration]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if owners.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Unsafe target declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{owner}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
#check LashofTwoHandleGermTransport.exists_straightened_front
#check LashofTwoHandleGermTransport.restore_handle_extension
#check LashofOriginalCubicalTwoHandleRestoration.CubicalIndexTwoHandleInput
#check LashofOriginalCubicalTwoHandleRestoration.identity_input_data
#check LashofOriginalCubicalTwoHandleRestoration.cubicalIndexTwoHandle_of_modelFamilyExtension
