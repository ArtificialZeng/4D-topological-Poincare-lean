import OriginalCubicalHandleRestoration
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD	{m}	{← findOLean m}"
 let ok : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for (n,c) in env.constants.toList do
  if let some idx := env.getModuleIdxFor? n then
   if env.header.moduleNames[idx.toNat]! == `OriginalCubicalHandleRestoration then
    if c.isAxiom || c.isUnsafe || c.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected owned declaration {n}"
    let axioms ← collectAxioms n
    unless axioms.all ok.contains do throwError "Rejected dependency {n}: {axioms}"
    liftIO <| IO.println s!"DECL	{n}	{axioms.toList}"
#check LashofOriginalCubicalHandleRestoration.cubicalIndexOneHandle_of_modelFamilyExtension
