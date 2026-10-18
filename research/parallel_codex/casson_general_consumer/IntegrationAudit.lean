import CappedChildrenReplacement
import ExplicitZeroChildComparison

run_cmd do
  let env ← Lean.getEnv
  for n in env.allImportedModuleNames do
    Lean.logInfo m!"IMPORT {n}"
  let mut checked : Nat := 0
  for (n, _) in env.constants.toList do
    if n.toString.startsWith "_private.CappedChildrenReplacement." then
      let axs ← Lean.collectAxioms n
      for a in axs do
        unless a == `propext || a == `Classical.choice || a == `Quot.sound do
          throwError "Unexpected axiom {a} in {n}"
      Lean.logInfo m!"PRIVATE {n} AXIOMS {axs}"
      checked := checked + 1
  Lean.logInfo m!"PRIVATE_COUNT {checked}"
