import OriginalEndNormalization
import Lean

set_option maxRecDepth 10000
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let target : Name := `OriginalEndNormalization
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  unless env.header.moduleNames.contains target do
    throwError "Missing owned module {target}"
  for m in env.header.moduleNames do
    liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
  let mut stored : Array Name := #[]
  let mut indexed : Array Name := #[]
  for idx in [:env.header.moduleNames.size] do
    if env.header.moduleNames[idx]! == target then
      for ci in env.header.moduleData[idx]!.constants do
        let n := ci.name
        stored := stored.push n
        if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
            (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Rejected safety {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do
          throwError "Rejected axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
  for (n, _) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if env.header.moduleNames[i.toNat]! == target then
        indexed := indexed.push n
  unless stored.size == indexed.size && stored.all indexed.contains do
    throwError "Native declaration coverage mismatch {stored.size} {indexed.size}"
  liftIO <| IO.println s!"COVERAGE\t{stored.size}\t{indexed.size}"

#check OriginalEndNormalization.exists_end_normalization
#check OriginalEndNormalization.calibration_empty_index
#check OriginalEndNormalization.calibration_finite_index
#check OriginalEndNormalization.calibration_two_centers
#print axioms OriginalEndNormalization.exists_end_normalization
#print axioms OriginalEndNormalization.calibration_empty_index
#print axioms OriginalEndNormalization.calibration_finite_index
#print axioms OriginalEndNormalization.calibration_two_centers
