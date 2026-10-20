import FiniteNormalReadingRegularValues
import FiniteTransverseParallelSlices
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`FiniteNormalReadingRegularValues,
    `FiniteTransverseParallelSlices]
  let moduleNames := env.header.moduleNames
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut count : Nat := 0
  let mut seen : Array Name := #[]
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned unproved axiom: {n}"
        count := count+1
        unless seen.contains m do seen:=seen.push m
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless targets.all seen.contains do throwError "Missing audited source"
  unless count>0 do throwError "No owned declarations audited"
  liftIO <| IO.println s!"COUNT_OWNED\t{count}"

#check @Poincare4D.NormalTubeParallelTransversality.exists_small_common_regular_normal_value
#check @Poincare4D.NormalTubeParallelTransversality.exists_small_common_finite_transverse_parallel_slice
#print axioms Poincare4D.NormalTubeParallelTransversality.exists_small_common_regular_normal_value
#print axioms Poincare4D.NormalTubeParallelTransversality.exists_small_common_finite_transverse_parallel_slice
