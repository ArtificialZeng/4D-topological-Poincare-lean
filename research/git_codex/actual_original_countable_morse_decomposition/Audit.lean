import OriginalCountableMorseDecomposition
import Lean

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let modules := env.header.moduleNames
  let target := `OriginalCountableMorseDecomposition
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if modules[idx.toNat]! == target then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy declaration: {n}"
        if ci.isAxiom then throwError "Unexpected owned mathematical axiom: {n}"
        count := count+1
        liftIO <| IO.println s!"AUDIT\t{target}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  if count<2 then throwError "Unexpectedly small declaration set {count}"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization
#check @Poincare4D.OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition
#print axioms Poincare4D.OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition
