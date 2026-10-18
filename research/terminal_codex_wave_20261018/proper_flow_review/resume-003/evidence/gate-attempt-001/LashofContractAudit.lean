import LashofHandleContract
import Lean

/-! A command-only native audit. The independent reader also inventories this
module itself after importing its freshly compiled object. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if env.header.moduleNames[i.toNat]! == `LashofHandleContract then
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial declaration {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "implemented_by declaration {n}"
        if ci matches .axiomInfo _ then throwError "New axiom {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Disallowed axioms {n}: {axs}"
        count := count + 1
  if count == 0 then throwError "Empty contract census"
